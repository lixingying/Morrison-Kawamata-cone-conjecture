# Xingying Li’s research timeline

*The Morrison–Kawamata cone conjecture in dimension three*

## [Read Xingying Li’s public Codex conversation](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f)

The records indicate that **both the 281-page original manuscript and the 279-page revision existed by 14 December 2026**. All times are Beijing time (UTC+8) unless marked UTC.

## Archived manuscripts

| Manuscript | Git commit | Theorem 1.1 | Proof of Theorem 1.1 |
| --- | --- | ---: | ---: |
| [281-page original manuscript](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/74ab1beb77ff49fdf44b76170e758382d2d9a36d/Threefold-Cone-Argument.pdf) | [`74ab1be`](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/commit/74ab1beb77ff49fdf44b76170e758382d2d9a36d) | PDF p. 4 | PDF p. 275 |
| [279-page revision](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/d97dcb6949069988389bd889d24716af1f991a79/Threefold-Cone-Argument.pdf) | [`d97dcb6`](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/commit/d97dcb6949069988389bd889d24716af1f991a79) | PDF p. 4 | PDF p. 273 |

Page numbers count the cover as PDF page 1. In either file, search for `Proof of Theorem 1.1` to find the concluding argument.

[Source excerpts, GitHub event and PDF checksums](Source-excerpts.md)

## How to verify the date

1. **Find both manuscripts.** Codex mentions the [281-page manuscript](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#item-58-1642) and later reports [recompiling the 279-page revision from source](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#item-58-1763). Both messages precede the work period labelled [`Worked for 21h 20m 39s`](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#message-64).
2. **Match the commits.** After that period, the conversation lists [four commits](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#message-68), then [two more](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#message-72). Codex first finds the [private repository empty](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#item-61-2) and then reports [pushing ten commits ending at `dee3014`](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#message-74). Compare the six commit IDs with the last six entries in the [ten-commit history](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/commits/dee301448da8d8a1426c8525cb91dfe5ff29f333/), in chronological order. The first two commits contain the PDFs in the table above.
3. **Verify the creation time of the `main` branch.** Search [GitHub’s branch creation records](https://api.github.com/repos/lixingying/Morrison-Kawamata-cone-conjecture/activity?activity_type=branch_creation) for event `54803626366`. Check that `activity_type` is `branch_creation`, `ref` is `refs/heads/main`, `before` is all zeros and `after` is `dee301448da8d8a1426c8525cb91dfe5ff29f333`. The `after` field identifies `dee3014` as the tip of `main` when the branch was created, matching the commit reported by Codex. GitHub’s `timestamp` is `2026-12-15T10:33:17Z` (UTC), or **15 December at 18:33:17** in Beijing.

## Why this gives an upper bound

Codex reported recompiling the revision before the recorded work period began. After that period ended, Codex found the GitHub repository empty. The full work period therefore falls between the report and the creation of `main`. Subtracting **21 h 20 min 39 s** from the branch creation time gives an upper bound on the time of the report. Any additional elapsed time places the report earlier.

| Step | Beijing time |
| --- | ---: |
| Creation of the `main` branch on GitHub | 15 Dec 2026, 18:33:17 |
| Subtract the recorded work period | 21 h 20 min 39 s |
| **Latest possible time of the recompilation report** | **14 Dec 2026, 21:12:38** |

This bound assumes that the displayed order and duration are accurate and that the GitHub event matches the commit reported by Codex. The same upper bound applies to the earlier report of the 281-page manuscript. The calculation uses no local Git timestamps.

Both versions were archived in one operation. The two commits record **14 December 2026 at 03:39:09**. The public conversation does not independently confirm that exact commit time or identify the PDF files by checksum.

*Finding the messages.* If a link opens at the top, expand `Worked for 2d 57m 10s` and search for `279 页修订长稿`. For the repository check, expand `Worked for 2m 1s` and search for `空白私有仓库`.
