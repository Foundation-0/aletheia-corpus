(() => {
  const repo = 'Trinkle23897/beating-neural-nets';
  const github = 'https://github.com/' + repo + '/issues';
  const api = 'https://api.github.com/repos/' + repo + '/issues';
  const legacyTitle = 'Comment: ' + document.title;
  const sections = [...document.querySelectorAll('.comments')];

  async function get(path) {
    const response = await fetch(api + path, {
      credentials: 'omit', cache: 'no-store',
      headers: { Accept: 'application/vnd.github.full+json' },
    });
    if (!response.ok) throw new Error('GitHub ' + response.status, { cause: response.status });
    return response.json();
  }

  function element(tag, cls, text = '') {
    const node = document.createElement(tag);
    node.className = cls;
    node.textContent = text;
    return node;
  }

  function link(url, text, cls = '') {
    const a = element('a', cls, text);
    a.href = url;
    return a;
  }

  const reactionTypes = [
    ['+1', '👍'], ['-1', '👎'], ['laugh', '😄'], ['hooray', '🎉'],
    ['confused', '😕'], ['heart', '❤️'], ['rocket', '🚀'], ['eyes', '👀'],
  ];

  function appendReactions(content, reactions, zh) {
    if (!reactions) return;
    const row = element('div', 'comment-reactions');
    row.setAttribute('role', 'group');
    row.setAttribute('aria-label', zh ? '表情反应' : 'Reactions');
    for (const [key, emoji] of reactionTypes) {
      const count = reactions[key];
      if (Number.isSafeInteger(count) && count > 0) {
        row.append(element('span', '', emoji + ' ' + count));
      }
    }
    if (row.childElementCount) content.append(row);
  }

  function comment(item, zh, replies) {
    const card = element('div', 'comment');
    const avatar = element('img', '');
    avatar.alt = '';
    avatar.loading = 'lazy';
    if (item.user?.avatar_url) avatar.src = item.user.avatar_url;
    const content = element('div', '');
    const info = element('div', 'comment-info');
    const date = new Date(item.created_at).toLocaleDateString(zh ? 'zh-CN' : 'en', { dateStyle: 'medium' });
    info.append(link(item.user?.html_url || item.html_url, item.user?.login || 'ghost'),
                link(item.html_url, date));
    content.append(info);
    if (replies && item.title !== legacyTitle) {
      content.append(link(item.html_url, item.title, 'comment-title'));
    }

    if (item.body?.trim()) content.append(renderCommentBody(item));
    appendReactions(content, item.reactions, zh);
    if (replies) {
      const actions = element('div', 'comment-actions');
      if (!item.locked) actions.append(link(item.html_url + '#new_comment_field', zh ? '回复' : 'Reply'));
      actions.append(link(item.html_url, zh ? '查看讨论' : 'View thread'));
      content.append(actions);
      if (item.comments) {
        const nested = element('div', 'replies');
        const thread = replies.filter(r => r.issue_url === item.url);
        if (thread.length < item.comments) {
          nested.append(link(item.html_url, zh ? '在 GitHub 查看全部回复' : 'All replies on GitHub'));
        }
        nested.append(...thread.map(r => comment(r, zh)));
        content.append(nested);
      }
    }
    card.append(avatar, content);
    return card;
  }

  function render(section, issues, replies, more) {
    const zh = section.lang === 'zh';
    const total = issues.reduce((n, issue) => n + 1 + issue.comments, 0);
    const count = String(total) + (more ? '+' : '');
    const header = element('header', '');
    const summary = element('div', '');
    summary.append(element('strong', '', count + (zh ? ' 条评论' : count === '1' ? ' comment' : ' comments')));
    const subtitle = element('small', '');
    subtitle.append(link(github, zh ? '在 GitHub Issues 查看全部讨论' : 'See all discussions on GitHub Issues'));
    summary.append(subtitle);
    header.append(summary, link(github + '/new', zh ? '参与讨论' : 'Join discussion', 'join'));
    section.prepend(header);
    section.querySelector('[role=status]').textContent = total ? '' : zh ? '还没有评论。' : 'No comments yet.';
    section.append(...issues.map(i => comment(i, zh, replies)));
  }

  async function show() {
    for (const section of sections) {
      section.querySelector('[role=status]').textContent = section.lang === 'zh' ? '正在加载评论…' : 'Loading comments…';
    }
    let page;
    try {
      page = await get('?state=all&sort=created&direction=desc&per_page=100');
    } catch (error) {
      for (const section of sections) {
        const zh = section.lang === 'zh';
        const status = section.querySelector('[role=status]');
        if (error.cause === 404 || error.cause === 410) {
          status.textContent = zh ? '评论暂未开放。' : 'Comments aren’t open yet.';
        } else {
          const retry = element('button', '', zh ? '评论加载失败，点击重试' : 'Couldn’t load comments. Try again');
          retry.onclick = show;
          status.replaceChildren(retry);
        }
      }
      return;
    }

    // Both translations share the same two requests, regardless of the number of threads.
    const issues = page.filter(i => !i.pull_request);
    const replies = issues.some(i => i.comments)
      ? await get('/comments?sort=created&direction=desc&per_page=100').catch(() => [])
      : [];
    replies.reverse();
    sections.forEach(s => render(s, issues, replies, page.length === 100));
  }

  const observer = new IntersectionObserver(entries => {
    if (!entries.some(e => e.isIntersecting)) return;
    observer.disconnect();
    show();
  }, { rootMargin: '800px 0px' });
  sections.forEach(section => observer.observe(section));
})();
