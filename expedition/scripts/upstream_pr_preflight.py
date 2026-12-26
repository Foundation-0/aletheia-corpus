#!/usr/bin/env python3
"""Read-only, fail-closed upstream PR preflight. Run immediately before submission.

Use --repo-dir and --head-ref, or --pr, or --touched-file with --base-sha.
A PASS is a point-in-time observation, not a lock against subsequent changes.
"""
import argparse
import json
import re
import subprocess
import sys
from unittest.mock import patch
from urllib.parse import quote

ISSUES = re.compile(r'(?<![\w#])#([1-9][0-9]*)\b')
FOREIGN_REF = re.compile(r'[\w.-]+/[\w.-]+#[1-9][0-9]*|github\.com/[\w.-]+/[\w.-]+/(?:issues|pull)/[1-9][0-9]*', re.I)
LEAKS = re.compile(r'/home/|Co-Authored-By|LPI-\d+|EXP-Q|SOP-\d+|task-\d+', re.I)
SHA = re.compile(r'^[0-9a-f]{40}$')
REPO = re.compile(r'^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$')


class GateError(Exception):
    pass


def run(*args, cwd=None):
    try:
        p = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False, text=True, encoding='utf-8')
    except (OSError, UnicodeError) as exc:
        raise GateError(str(exc)) from exc
    if p.returncode:
        raise GateError('command failed: ' + ' '.join(args[:3]) + ': ' + p.stderr.strip()[:400])
    return p.stdout


def api(path, pages=False):
    args = ['gh', 'api']
    if pages:
        args += ['--paginate', '--slurp']
    args.append(path)
    try:
        data = json.loads(run(*args))
    except json.JSONDecodeError as exc:
        raise GateError('invalid API JSON: ' + path) from exc
    if pages:
        if not isinstance(data, list) or any(not isinstance(page, list) for page in data):
            raise GateError('unexpected paginated API response: ' + path)
        return [item for page in data for item in page]
    if not isinstance(data, dict):
        raise GateError('unexpected API response: ' + path)
    return data


def files_from_api(items):
    files = set()
    for item in items:
        name = item.get('filename')
        if not isinstance(name, str) or not name:
            raise GateError('missing filename')
        files.add(name)
        if item.get('status') == 'renamed':
            previous = item.get('previous_filename')
            if not isinstance(previous, str) or not previous:
                raise GateError('missing previous filename for rename')
            files.add(previous)
    return files


def pr_files(root, number):
    items = api(root + '/pulls/' + str(number) + '/files?per_page=100', pages=True)
    if len(items) >= 3000:
        raise GateError('PR file list may be truncated at 3000 files')
    return files_from_api(items)


def issue_numbers(body, csv):
    found = {int(n) for n in ISSUES.findall(body)}
    if csv is not None:
        for n in csv.split(','):
            if not re.fullmatch(r'[1-9][0-9]*', n.strip()):
                raise GateError('invalid --issues')
            found.add(int(n.strip()))
    return sorted(found)


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo')
    p.add_argument('--base', default='main')
    p.add_argument('--repo-dir')
    p.add_argument('--head-ref')
    p.add_argument('--body-file')
    p.add_argument('--issues')
    p.add_argument('--exclude-pr', type=int)
    p.add_argument('--pr', type=int)
    p.add_argument('--touched-file', action='append', default=[])
    p.add_argument('--base-sha', help='full upstream ancestor SHA for --touched-file mode')
    p.add_argument('--json', action='store_true')
    p.add_argument('--self-test', action='store_true')
    return p


def emit(code, verdict, details, machine):
    data = {'verdict': verdict, 'exit_code': code, 'details': details}
    if machine:
        print(json.dumps(data, sort_keys=True, ensure_ascii=True))
    else:
        print('PREFLIGHT_VERDICT=' + verdict)
        for line in details[:10]:
            print(line.replace('\n', ' ')[:1000])
        if len(details) > 10:
            print('Further details omitted: ' + str(len(details) - 10))
    return code


def self_test():
    a = parser().parse_args(['--repo', 'o/r', '--touched-file', 'x', '--issues', '1, 2', '--json'])
    checks = [a.repo == 'o/r', a.base == 'main', a.touched_file == ['x'], a.json,
              issue_numbers('Closes #1, Fixes #2; Resolves #3; see #4 and #1', a.issues) == [1, 2, 3, 4],
              issue_numbers('#print and #0 and x#13', None) == [],
              all(LEAKS.search(x) for x in ['[REDACTED_SECRET:unix_home_path]', 'Co-Authored-By', 'LPI-194', 'EXP-Q', 'SOP-26', 'task-3']),
              not LEAKS.search('A clean public PR body'),
              files_from_api([{'filename': 'new', 'previous_filename': 'old', 'status': 'renamed'}]) == {'new', 'old'}]
    pages = [[{'filename': 'file-' + str(i)} for i in range(start, min(start + 100, 253))] for start in (0, 100, 200)]
    pages[2].append({'filename': 'renamed', 'status': 'renamed', 'previous_filename': 'old-name'})
    with patch(__name__ + '.run', return_value=json.dumps(pages)) as mock_run:
        found = pr_files('repos/o/r', 4)
    checks.extend([len(found) == 255, 'file-252' in found, 'old-name' in found,
                   mock_run.call_args.args == ('gh', 'api', '--paginate', '--slurp', 'repos/o/r/pulls/4/files?per_page=100')])
    if not all(checks):
        raise GateError('self-test failed')
    print('self_test: PASS')
    return 0


def preflight(a):
    if not a.repo or not REPO.fullmatch(a.repo):
        raise GateError('--repo must be owner/repo')
    if a.pr is not None and a.pr <= 0 or a.exclude_pr is not None and a.exclude_pr <= 0:
        raise GateError('PR numbers must be positive')
    root = 'repos/' + a.repo
    body = ''
    if a.body_file:
        with open(a.body_file, encoding='utf-8') as f:
            body = f.read()
    if FOREIGN_REF.search(body):
        raise GateError('cross-repository or URL issue references require separate verification')
    numbers = issue_numbers(body, a.issues)
    closed = []
    for n in numbers:
        issue = api(root + '/issues/' + str(n))
        if 'pull_request' in issue:
            raise GateError('#' + str(n) + ' is a PR, not an issue')
        if issue.get('state') not in ('open', 'closed'):
            raise GateError('unknown state for issue #' + str(n))
        if issue['state'] != 'open':
            detail = '#' + str(n) + ' state=' + str(issue['state']) + ' closed_at=' + str(issue.get('closed_at')) + ' state_reason=' + str(issue.get('state_reason'))
            try:
                events = api(root + '/issues/' + str(n) + '/events?per_page=100', pages=True)
                closing = [e for e in events if e.get('event') == 'closed']
                if closing:
                    e = closing[-1]
                    detail += ' closing_commit=' + str(e.get('commit_id')) + ' event=' + str(e.get('url'))
            except GateError:
                detail += ' closing_event=unavailable'
            closed.append(detail)
    if closed:
        return emit(2, 'FAIL_CLOSED_ISSUE', closed, a.json)
    leaks = sorted(set(m.group(0) for m in LEAKS.finditer(body)))
    if leaks:
        return emit(5, 'FAIL_BODY_HYGIENE', ['matches: ' + ', '.join(leaks)], a.json)
    modes = int(bool(a.repo_dir or a.head_ref)) + int(a.pr is not None) + int(bool(a.touched_file))
    if modes != 1 or bool(a.repo_dir) != bool(a.head_ref):
        raise GateError('choose --repo-dir with --head-ref, --pr, or --touched-file with --base-sha')
    if a.base_sha and not a.touched_file:
        raise GateError('--base-sha is only valid with --touched-file')
    live = api(root + '/commits/' + quote(a.base, safe='')) .get('sha')
    if not isinstance(live, str) or not SHA.fullmatch(live):
        raise GateError('missing live base SHA')
    if a.repo_dir:
        # Require the named local remote-tracking base; never fetch or mutate the checkout.
        local_base = run('git', 'rev-parse', '--verify', 'refs/remotes/origin/' + a.base + '^{commit}', cwd=a.repo_dir).strip()
        head = run('git', 'rev-parse', '--verify', a.head_ref + '^{commit}', cwd=a.repo_dir).strip()
        base = run('git', 'merge-base', local_base, head, cwd=a.repo_dir).strip()
        raw = run('git', '-c', 'core.quotepath=false', 'diff', '--no-ext-diff', '--name-only', '--no-renames', '-z', base + '..' + head, '--', cwd=a.repo_dir)
        touched = set(raw.split('\0')) - {''}
    elif a.pr:
        pr = api(root + '/pulls/' + str(a.pr))
        if pr.get('base', {}).get('ref') != a.base:
            raise GateError('PR base does not match --base')
        head = pr.get('head', {}).get('sha')
        if not isinstance(head, str) or not SHA.fullmatch(head):
            raise GateError('missing PR head SHA')
        comp = api(root + '/compare/' + live + '...' + head)
        base = comp.get('merge_base_commit', {}).get('sha')
        touched = pr_files(root, a.pr)
    else:
        base = a.base_sha
        touched = set(a.touched_file)
    if not isinstance(base, str) or not SHA.fullmatch(base):
        raise GateError('a full 40-character --base-sha or valid merge-base is required')
    if not touched or any(not f or '\n' in f or '\r' in f for f in touched):
        raise GateError('empty or invalid touched-file list')
    try:
        pages = json.loads(run('gh', 'api', '--paginate', '--slurp', root + '/compare/' + base + '...' + live + '?per_page=100'))
    except json.JSONDecodeError as exc:
        raise GateError('invalid comparison JSON') from exc
    if not isinstance(pages, list) or not pages or any(not isinstance(page, dict) for page in pages):
        raise GateError('invalid comparison pages')
    comparison = pages[0]
    if comparison.get('status') not in ('ahead', 'identical'):
        raise GateError('baseline is not an ancestor of live base')
    upstream = comparison.get('files')
    if any(not isinstance(page.get('commits'), list) for page in pages):
        raise GateError('missing comparison commits')
    commits = [commit for page in pages for commit in page['commits']]
    total = comparison.get('total_commits')
    if not isinstance(upstream, list) or len(upstream) >= 300 or not isinstance(commits, list) or not isinstance(total, int) or len(commits) != total:
        raise GateError('comparison incomplete or exceeds GitHub API limits')
    overlap = touched & files_from_api(upstream)
    if overlap:
        return emit(3, 'FAIL_UPSTREAM_DRIFT', ['live base=' + live, 'overlap: ' + ', '.join(sorted(overlap))], a.json)
    try:
        prs = json.loads(run('gh', 'pr', 'list', '--repo', a.repo, '--state', 'open', '--limit', '1000', '--json', 'number,title,headRefName,files'))
    except json.JSONDecodeError as exc:
        raise GateError('invalid PR list JSON') from exc
    if not isinstance(prs, list) or len(prs) >= 1000:
        raise GateError('open PR list incomplete or too large')
    excluded = {n for n in (a.exclude_pr, a.pr) if n is not None}
    collisions = []
    for pr in prs:
        n = pr.get('number')
        if not isinstance(n, int):
            raise GateError('invalid PR number')
        if n in excluded:
            continue
        overlap = touched & pr_files(root, n)
        if overlap:
            collisions.append('open PR #' + str(n) + ': ' + ', '.join(sorted(overlap)))
    # All merged PRs associated with commits in the base-to-live history.
    merged = set()
    for commit in commits:
        sha = commit.get('sha')
        if not isinstance(sha, str) or not SHA.fullmatch(sha):
            raise GateError('invalid comparison commit SHA')
        for pr in api(root + '/commits/' + sha + '/pulls?per_page=100', pages=True):
            n = pr.get('number')
            if not isinstance(n, int):
                raise GateError('invalid associated PR')
            if pr.get('merged_at') and n not in excluded:
                merged.add(n)
    for n in sorted(merged):
        overlap = touched & pr_files(root, n)
        if overlap:
            collisions.append('merged PR #' + str(n) + ': ' + ', '.join(sorted(overlap)))
    if collisions:
        return emit(4, 'FAIL_PR_COLLISION', collisions, a.json)
    return emit(0, 'PASS', ['base=' + base + ' live=' + live, 'issues=' + str(len(numbers)) + ' touched_files=' + str(len(touched)) + ' open_prs=' + str(len(prs))], a.json)


def main():
    a = parser().parse_args()
    try:
        return self_test() if a.self_test else preflight(a)
    except (GateError, OSError, UnicodeError, ValueError, KeyError, TypeError) as exc:
        return emit(1, 'FAIL_ERROR', [str(exc)], a.json)


if __name__ == '__main__':
    sys.exit(main())
