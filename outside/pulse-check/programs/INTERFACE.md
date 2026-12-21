# Interface of the held-out program and the matching program

Both programs are standard library only. Run them with `python3 -I -B <script> ...` (Python 3.12). They read only the paths given
on the command line and write only the `--out` file. Output is identical under `-I -B`, `-I -O -B` and `-I -B -W error`.
`PROGRAM_HASHES.txt` holds the SHA-256 of each program file.

Readings that the plan does not fix are stated in the plan's amendment entries.

## 1. heldout_program.py

```
python3 -I -B heldout_program.py \
    --discovery <packdir> --sealed <packdir> \
    --patterns <patterns.json> --patterns-sha256 <64 hex> \
    --run <run label, for example H1> --out <results.json> \
    [--draws 9999] [--decoys 100] [--candidates 200]
```

Only the first six options are used for the real run. The bracketed options exist for tests. With any of them at a
non-default value, `plan_conformant` in the output is false. The held-out runner passes none of them.
Since the plan's amendment entries, `--strata-reading` and `--undefined-decoy` are removed (passing them is exit 2).

### Pack folders
Each of `--discovery` and `--sealed` is a folder holding exactly the two files of the blind pack format:

- `board.jsonl`: one JSON object per line with `seq` (integer), `agent`, `text`, `time` (`YYYY-MM-DD HH:MM:SS`. The form without seconds, `YYYY-MM-DD HH:MM`, is read too and means second 00), optional `kind`, `request_id`.
- `audit.md`: a markdown table of audit rows, parsed by the rule of section 4 below: lines that start with a pipe and a space and whose first cell begins with `AUDIT-`. Cells 1 to 4 are id, time, Author, Target / Claim. The time must be `YYYY-MM-DD HH:MM` or `YYYY-MM-DD HH:MM:SS` (read at its minute).
  The novelty and verdict cells are found by their start (after skipping leading asterisks, backticks and spaces). A bar inside a cell is written `\|`. Rows that cannot be read are counted by reason in `skipped_audit_rows` and left out.

The discovery pack is the reader's pack (posts 1 to 800 and its audit rows). The sealed pack is the sealed part in the same format
(posts 825 to 1015 and its audit rows). The program does not filter by seq or time: it trusts the packs.

### patterns.json
The raw bytes are hashed with SHA-256 and compared with `--patterns-sha256` (hex, any case) before anything else is read. A list of
at most 5 objects with the keys of protocol section 7: `id` (P01 to P05, distinct), `family` (F1 to F7), `unit`, `outcome` or
`variable`, `group_variable`, `group_a`, `group_b`, `cut` (post number as integer, or a clock time `YYYY-MM-DD HH:MM[:SS]`, or null),
`hour_bin_a`, `hour_bin_b`, `stratifier`, `k` (F3), `term_a`, `term_b` (F5), `direction` (`plus` or `minus`). `discovery_D`,
`discovery_units_a`, `discovery_units_b` and unknown keys are ignored. A missing key counts as null.

Accepted spellings (case-insensitive, spaces, underscores and hyphens treated alike):
- family: `F1` to `F7`.
- All spellings are trimmed and matched case-insensitively: id, family, direction, unit, outcome, variable names, and the defined words
  `round` and `audit_category` values. Names of agents, Authors and terms stay case-sensitive.
- unit: `audit row` (or `row`), `post`, `tagged post`, `pair`, `term`. Allowed per family: F1 row or post. F2 tagged post. F3 post or row.
  F4 pair. F5 post. F6 post or row. F7 term.
- F1 outcome: `VERIFIED`, `PARTIAL`, `FALSIFIED` (rows, which may also be written `verdict_class=VERIFIED`) and `brief`, `post_length>2000` (posts).
- grouping and stratifier variables: `agent` (posts), `Author` (rows), `audit_category`, `round` (rows), `hour_bin`, `calendar_day`.
  Group values are text: hour bins `0`, `6`, `12`, `18`. Calendar day `YYYY-MM-DD`.
- Exactly one form: a `cut`, or two hour bins, or `group_variable` with `group_a` and `group_b`. F5 takes none of them and two terms from
  the discovery vocabulary. F7 may also take none (whole part). F3 takes a cut or two hour bins and uses `group_variable` for the
  concentration groups (`agent` for posts, `Author` or `audit_category` for rows). A stratifier is for F1 and F2 only.
- Group values or hour bins given out of plain text order are swapped and the direction flipped. This is reported as
  `swapped_to_text_order`. Hour bins compare as text, so `12` sorts before `6`.

### Refusals and exit codes
| Exit code | Meaning |
|---|---|
| 0 | ran. Results written. Includes the case where some patterns are refused alone (see below) |
| 2 | input error: missing or unreadable file or folder, malformed pack or JSON, bad command line (including an option that no longer exists) |
| 3 | `patterns.json` hash does not match `--patterns-sha256`. Nothing is written |
| 4 | the file is a JSON value but not a list. Nothing is written (the only list-level refusal) |

A pattern that breaks a pattern-level rule (outside the menu, cut outside the discovery part, an F5 term not in the discovery vocabulary, and so on) is
not fatal: it gets `status: REFUSED`, `refusal_kind: pattern` and a `reason` in `results.json`, the other patterns run, and it uses one of the 5 slots (and one of the 3 per family when its family is readable).
Cap refusals: walking the entries in file order, a repeated id after the first, any entry once 5 slots are used, and the fourth and later entry of one family are refused individually (`refusal_kind: cap`) and use no slot. So at most 5 patterns, and at most 3 per family, are ever tested. The file itself is not refused.
A message goes to stderr for exit codes other than 0. On success stdout has one line per pattern: `id status labels`.

### results.json
A JSON object (keys sorted, 1-space indent). Top level: `program`, `program_sha256`, `run`, `patterns_sha256`, the SHA-256 of the four pack files,
`draws`, `decoys`, `candidates`, `plan_conformant`, `vocabulary_size`, `skipped_audit_rows`, and `patterns`: a list in input order.
Per pattern:

- `id`, `family`, `unit`, `form` (`cut`, `bin`, `group`, `whole`, `none`), `direction` (after normal form), `swapped_to_text_order`, and the normalised spec fields.
- `seed_key_template` and `seed_key_examples`: the key text is `pulse-check|v1|<run>|<pattern id>|<net>|<null>|<draw>`, nets `N1` and `N2`, nulls `S`
  (shuffled) and `T` (time-structure), draws 1 to 9999. Decoys use unit `<id>-D001` to `<id>-D100`, net `NA`, null `G` (shift) or `H` (block),
  draws 1 to 200 for the candidates and 201 for the shift or the block permutation.
- `nets.N1`, `nets.N2`: `defined`, `units_pooled`, `block_length` (12 for post units, 4 otherwise), `full_blocks`, `capacity_ok`, `units_a`, `units_b`,
  `strata`, and, when tested, `D`, `sign_matches_direction`, `p_shuffled`, `p_shuffled_count`, `p_time_structure`, `p_time_structure_count`
  (p is (1 + count) over (draws + 1). The count is of null values at least as extreme in the direction).
  The capacity facts are computed before any statistic. A pattern with fewer than 8 full blocks in a net, or with a net not defined, is not tested.
- `all_four_p_at_most_1_over_80`, `sign_matches_in_both_nets`.
- `lag1_discovery` (null when undefined), `pass_level` (`95th smallest of 100` or `99th smallest of 100`), `pass_level_reason`, `lag1_above_0_95`.
- `block_decoy_length`, `block_decoy_rho`, `effect_in_direction`.
- `decoy_primary`: `defined`, `threshold`, `level_index_1based`, `pass`, `effects_sorted` (100 values).
- `decoy_block`: `defined`, `threshold`, `pass`, `effects_sorted`. `block_reading_simulated_rates`: nearest cell of the plan's block rows.
- `discovery_check`: recomputed discovery units and D, for information only.
- `floor`: `met` (boolean) and the discovery units and effect behind it (the floors of protocol section 5 on the recomputed discovery units and D. F5: expected at least 5 and observed over expected at least 2. F7 whole part: at least 20 discovery terms). A pattern below a floor is still tested, gets the label `floor not met`, and cannot survive.
- `status`: `SURVIVOR`, `NOT_SHOWN`, `CAPACITY_FAIL`, `NOT_TESTABLE` (with `reason`: `no second instrument`, for F1 on posts with outcome brief and for F6 on audit rows), `REFUSED` (with `reason`). `survivor`: boolean (false for NOT_TESTABLE and REFUSED, absent for CAPACITY_FAIL).
- `labels`: any of `decoy-sensitive`, `passes the block reading only`, `not separated from serial correlation`, `detection not validated` (survivors of F2 to F7),
  and messages for undefined parts.

A pattern survives only if all four p-values are at most 1/80, the sign of D matches the direction in both nets, the primary decoy check passes, and the floors are met.

### Rules fixed by the plan's amendment entries
- Strata: for the shuffled null the strata are agent by hour_bin (plus the stratifier), with the group-defining variable dropped: agent when the groups are agents or Authors or F3 groups by agent or Author, hour_bin when the groups are hour bins (group form or hour-bin windows). Cut patterns keep agent by hour_bin. The block null is unchanged (one shuffle of the whole pooled sequence).
- F5 decoys: candidates are term pairs of the discovery vocabulary with an expected co-occurrence of at least 5 in discovery (cells agent by hour_bin), drawn by `randrange` over the sorted eligible pairs. Keys G and H, draws 1 to 200, 201 for the shift or block permutation. For a candidate pair written in plain text order, the second term is the later one.
  Only that term's indicator is shifted (or block-permuted) over the pooled time-ordered posts, while the first term, the agents, the hour bins and the times stay in place (whole posts' term sets are not shifted). Best by largest absolute (observed minus expected) in discovery. The effect is that pair's sealed (observed minus expected) in the sign of its discovery value.
- F7 over the whole part: D is the share of terms first used in the sealed part that at least 2 other agents use inside the window (net 2: 5,400 s). The shuffled null permutes the agent labels of the sealed posts inside hour_bin cells, the block null permutes the agent label sequence in blocks of 12. Both recompute which terms spread.
  Decoys (draw 201 only) shift or block-permute the agent labels of all posts and recompute the sealed share. Direction plus passes at the 95th smallest of 100 (99th at the stricter level). Direction minus passes at the 5th smallest or lower (1st at the stricter level). The sign check does not apply (D is a share). Cut and hour-bin F7 keep the frozen nulls.
- Cuts: a row (or a pair made from rows) is before a cut at post s when its minute is strictly earlier than the minute of post s. A row in that minute is after. A clock-time cut treats rows the same way (by minute). Units with second-resolution times are before if earlier, or equal with a lower seq.
- Reader numbers for the real runs are exactly H1 and H2 (the program accepts any label for tests).

## 2. matching_program.py

```
python3 -I -B matching_program.py lists    --a <list.json> --b <list.json> --out <out.json> [--ids-a P01,P02] [--ids-b ...] [--board <board.jsonl>]
python3 -I -B matching_program.py ledger   --ledger <ledger.json> --a <list.json> --b <list.json> --out <out.json> [--ids-a ..] [--ids-b ..] [--board ..]
python3 -I -B matching_program.py baseline --a <list.json> --b <list.json> --universe <entries.json> --unit CAR|SUR --out <out.json> [--draws 9999] [--ids-a ..] [--ids-b ..] [--board ..]
```

- A list file is a JSON list of pattern objects in the `patterns.json` format. `--ids-a` and `--ids-b` keep only those ids (the survivor lists).
- A ledger file is a JSON list. Each entry is either a pattern object (with an `id`), or `{"id": ..., "flag": "RECOVERABLE" | "NOT_RECOVERABLE_BY_DESIGN", "menu": {pattern object}}`.
  Entries with a flag other than RECOVERABLE are reported as not recoverable by design and not compared.
- `--board` is the discovery `board.jsonl`. It is needed only when a cut is a clock time (it is converted to the nearest post number. Seq cuts need no board).
- `--universe` is the JSON file written by `universe_tool.py` (section 7): an object with `discovery_pack_sha256` and `families` keyed F1 to F7, each with `mode`, `attempts`, `accepted` and `entries`. It is for the chance baseline only. The baseline draws `random.sample` per family from each family's `entries` list and prints the label `post hoc (seed rule added)`.
  A file in any other layout is exit 2.
- Time forms: a clock-time cut in a list file is read as `YYYY-MM-DD HH:MM` or `YYYY-MM-DD HH:MM:SS`. Board times in `--board` with or without seconds.

The "same pattern" rule: same family, unit, outcome (F1), group variable (also F3 concentration variable), F3 k, F5 unordered term pair, form (cut, hour bin,
group, none or whole), group values or hour bins as an ordered pair after the text-order normal form, or cuts within 30 posts, same stratifier or both absent,
same direction sign after the normal form. The text of `variable` is ignored for F2 to F7.

Matching is one-to-one maximum. Ties are broken by pattern id (the first list in id order takes the smallest id it can while keeping the maximum size).
J = M / (N1 + N2 - M). It is `undefined` if both lists are empty, and 0 if exactly one is empty.

Output `lists`: `n_a`, `n_b`, `matches` (list of `{a, b}`), `M`, `J` (`fraction` and `float`, or the text `undefined (both lists empty)`), `pairs` (every cross pair with `same` and `differs_in`).
Output `ledger`: `rows` (each with `result`: `recovered independently`, `single`, `not recovered`, `not recoverable by design`, and the matching ids per reader), `new`, `M`, `J`.
Output `baseline`: `observed_J`, `draws_with_J_at_least_observed`, `share_at_least` (count over draws), `p_with_plus_one`, `seed_key_template`.
The baseline draws, for each of the draws 1 to 9999, a list per reader of the same size and family mix, using `random.sample` over the universe entries of each family.
The seed key is `pulse-check|v1|MATCH|<CAR|SUR>|NA|M|<draw>`.

A list entry that is outside the menu is not fatal: it is reported under `refused` (list, id, reason), never matches, and still counts in N for J (for the carried lists `--a` and `--b`, after the cap walk below. Cap refusals are not in N, and the ledger rows are not capped). Spellings are trimmed and case-insensitive as in the held-out program. (This is the plan author's reading for this program.)

Exit codes: 0 ok. 2 input error or bad command line. 5 a clock-time cut needs `--board`. (Exit 4 is no longer used by the matching program for refused entries.)

## 3. Tests and synthetic study scripts (support files, not part of the committed test program)

```
python3 -I -B       test_programs.py plain      # the check count printed in the last line of the output; also run as: -I -O -B ... O   and   -I -B -W error ... Werror
python3 -I -B       rates_study.py <null|plant|chain833|chain95> <reps> <draws>
```
`test_programs.py` and `rates_study.py` load `synth.py`, `heldout_program.py` and `matching_program.py` by path from their own folder and write only under `tmp/`.
`sbx.sh` runs a Python command inside the no-network, write-limited sandbox (`./sbx.sh -I -B <script> <args>`).

## 4. Audit table parsing
Audit rows are the lines that start with a pipe and a space and whose first cell, after removing asterisks, backticks and spaces, begins with `AUDIT-`. Cells are split on pipes not escaped by a backslash.
Cells 1 to 4 are id, time, Author, Target / Claim. The time cell, stripped of asterisks, backticks and spaces at its ends, must be `YYYY-MM-DD HH:MM` or `YYYY-MM-DD HH:MM:SS`. The seconds form is read at its minute and the seconds are dropped. Any other form is left out and counted under `no_minute_time`.
Before the novelty and verdict tests leading asterisks, backtick marks and spaces of a cell are skipped in any number and order. The test is then case-sensitive and nothing inside the word is removed (`x**VERIFIED`, `verified` and `VERI*FIED` are not verdict cells).
The novelty cell is the first cell from position 5 whose text starts with `N0`, `N1` or `N2`. The verdict cell is the first later cell that starts with VERIFIED, FALSIFIED, PARTIAL or FRAGILE. Without a novelty cell, the verdict cell is the first such cell from position 5.
Rows with fewer than 4 cells, no id, no minute time or no verdict cell are left out and counted by reason in `skipped_audit_rows` (`{"discovery": {reason: count}, "sealed": {...}}`. Reasons `fewer_than_4_cells`, `no_id`, `no_minute_time`, `no_verdict_cell`). Ties in time are broken by file order everywhere.
(The older text in section 1 saying rows are skipped on "no id or no parsable time" is superseded by this section.)

## 5. Matching program caps
For the carried lists `--a` and `--b` the program applies the same cap walk as the held-out program: cap refusals are not in N, pattern-level refusals stay in N as unmatched entries (reported under `refused`). Survivor lists, given with `--ids-a` and `--ids-b`, hold survivors only.

## 6. Points settled by the plan's amendment entries
(a) Exit 4 of the held-out program is only for a patterns file that is not a JSON list (an unreadable file is exit 2). More than 5 patterns, more than 3 of a family and repeated ids never give exit 4: those entries are refused individually (`refusal_kind: cap`). (b) The audit-table rule and the time-cell stripping are in section 4.
(c) In the matching program, pattern-level refusals stay in N of a carried list as unmatched entries and cap refusals are left out of N (section 5). (d) The F5 decoy rule is in section 1 (the second term's indicator over the pooled time-ordered posts).
Time forms accepted: board post times with or without seconds. Audit-table times in both forms, `YYYY-MM-DD HH:MM` and `YYYY-MM-DD HH:MM:SS`, where the seconds form is read at its minute and the seconds are dropped. Clock-time cuts in patterns and in matching lists in both forms. `test_programs.py` (`t_universe`) shows the forms are read.

## 7. Universe tool
```
python3 -I -B universe_tool.py --discovery <packdir> --out <universe.json> [--max-enumerate 2000000] [--max-accepted 200000] [--max-attempts 1000000] [--families F1,F2,...]
```
Reads the discovery pack only (the two files of section 1). Uses the held-out program's own statistic and floor code (`heldout_program.py` in the same folder). Exit 0 ok, 2 input error. The bracketed options are for tests.
Entry space, orders, enumeration, floors, direction (sign of the discovery D, D of zero not eligible) and the sampler (key `pulse-check|v1|MATCH|UNIV-F<n>|NA|M|<attempt>`, attempts 1 to 1,000,000, stop at 200,000 accepted) follow the addendum text. A family with more than the enumeration limit of eligible entries is discarded and sampled.
Output: `{"discovery_pack_sha256": {"board.jsonl": <hex>, "audit.md": <hex>}, "families": {"F1": {"mode": "enumerated"|"sampled", "attempts": n, "accepted": n, "entries": [...]}, ...}, "note": ...}`.
An entry has the fields family, unit, outcome, form (cut, groups, bins, none, whole), group_variable, group_a, group_b, cut, hour_bin_a, hour_bin_b, stratifier, k, term_a, term_b, direction, discovery_D, units_a, units_b (not applicable fields are null, hour bins are numbers, written in plain text order as a pair, so 12 before 6). Sampled sets are not exactly uniform over the eligible entries.
For whole-part F7, `units_a` is the number of discovery terms and `discovery_D` the share. For F5, `discovery_D` is observed minus expected and the unit counts are null.
