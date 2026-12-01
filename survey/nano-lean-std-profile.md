# nano-lean：Std NDJSON 検査のプロファイル

## 対象と条件

- nano-lean `v0.4.4`、commit `a9f57bb98ef52713ff24a248c50189de0faa8502`。Rust `1.97.1`、`release`、`vstats` feature 有効、worker 1 本、既定の値ベースカーネル。受理キャッシュは使用していない。
- 計測日：2026-12-01（JST）。内部カウンタ記録と perf 記録はそれぞれ別のプロセスで実行した。
- 入力は Lean `leanprover/lean4:v4.34.1` の `Std` と依存モジュールを `olean-export 0.6.0` で書き出した NDJSON。`575,067,128` bytes、SHA-256 `8cee2cccd8b5dcc709e5238cbf0b016825ebe4e7b1f8b30430db55c83ae2607f`。生成時の出力は 1,020 modules、113,184 constants、561,945 names、904 levels、9,757,979 exprs。入力実体：[std-v4.34.1.ndjson](../reference/nano-lean/.local/std-v4.34.1.ndjson)。
- 環境：Linux `7.0.0-1019-nvidia`、AArch64、Cortex-X925 × 10 + Cortex-A725 × 10。CPU 固定や統計的な反復測定は行っていない。以下は内部カウンタ記録と `perf record` を別々に各 1 回実施した結果である。
- 内部カウンタの実行は**全宣言ログを有効化した計測**。ログの出力と圧縮へのパイプ待ちのオーバーヘッドを含み、通常の release 実行時間とは直接比較できない。`/usr/bin/time` はチェッカープロセスを計測し、別の gzip プロセスの CPU 時間は含まない。
- `perf` は `7.0.14`、Lean の commit は `5045d0056413266e57c625dcd7c365b10e377c52`。使用した `target/release/nl-fast` の SHA-256 は `647ed43f1b1d80a966d10c7e8252ac37294eb15c86b5e16cacd10643d76bec7a`。
- 保存した `perf.data` の SHA-256 は `6e823893516eb0a174525dda088930c52fcb27d25d223e9ea62043b82ef504d5`、`vstats.log.gz` は `332fef6413d3da5ccef6da40f948c678657fc6b2c28fb7a017fd3f181338ecde`。

> 入力と生プロファイル・ログを置いた `reference/nano-lean/.local/` は、クローン側の `.gitignore` に含まれるローカル成果物である。通常の Git 管理やクローンの再取得では引き継がれないため、別環境へ移す場合は必要なファイルを別途保存する。

## 再現コマンド

以下は `reference/nano-lean` ディレクトリから実行する。生成結果は `.local/` 以下に置く。

```sh
cargo build --release --locked --features vstats --bin nl-fast
cargo install olean-export --version 0.6.0 --locked --root .local/tools
mkdir -p .local
.local/tools/bin/olean-export -j 4 \
  -L "$(elan run leanprover/lean4:v4.34.1 lean --print-libdir)" \
  Std -f ndjson -o .local/std-v4.34.1.ndjson

export NL_VSTATS=1 LC_ALL=C
/usr/bin/time -v -o .local/std-v4.34.1.time.txt \
  target/release/nl-fast -j 1 .local/std-v4.34.1.ndjson \
  >.local/std-v4.34.1.stdout.txt \
  2> >(gzip -c >.local/std-v4.34.1.vstats.log.gz)
wait
```

`NL_VSTATS` がある場合、値カーネルは宣言ごとのカウンタ、arena、テーブル、unfold 上位と全体集計を出す（[stats.rs](../reference/nano-lean/src/value_checker/stats.rs#L142-L207)）。宣言名の `.`, `_private` 等を含めログを加工せず圧縮保存した。上記 `wait` は process substitution の gzip が終わるまで待つために必要。

## 内部カウンタの結果

| 指標 | 実測 |
|---|---:|
| 終了コード | 0 |
| 検査した宣言 | 100,829 |
| 検査失敗 / fallback | 0 / 0 |
| import | 360.15 ms |
| checker 表示の検査時間 | 23.40 s |
| wall time | 23.77 s |
| user CPU / system CPU | 8.22 s / 15.60 s |
| 最大 RSS | 642,992 KiB |
| 作成した値 `vals` | 19,957,006 |
| 評価 `evals` | 29,996,796 |
| 適用 `applies` | 16,527,290 |
| WHNF `whnfs` | 707,603 |
| 定義展開 `unfolds` | 2,197,189 |
| メモヒット `memo_hits` | 25,210,358 |
| 定義等価 `deq_calls` | 22,830,104 |
| うち pointer 等価 `deq_ptr_eq` | 19,297,085 |
| probe / probe 中 work tick | 333,262 / 15,436,000 |
| session reset | 58 |

`exhausted=1,179` は内部 probe カウンタであり、宣言検査失敗 1,179 件を意味しない。native inductive 検査は 1,044 blocks、合計 0.026 s、legacy は 0 blocks。ブリッジ数は quotient 4、inductive 1,044、constructor 1,695、recursor 1,048。

### 宣言別 `evals` 上位

| 宣言 | `evals` |
|---|---:|
| `Std.Tactic.BVDecide.BVExpr.bitblast.goCache_Inv_of_Inv._mutual` | 476,981 |
| `Std.Tactic.BVDecide.BVExpr.bitblast.goCache_decl_eq._mutual` | 279,223 |
| `_private.Init.Data.Vector.Extract.0.Vector.extract_append._proof_1` | 172,628 |
| `_private.Init.Data.Array.Extract.0.Array.extract_append._proof_1_1` | 168,544 |
| `Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go_denote_eq._unary` | 120,424 |

これは **評価回数の順位**であり、各宣言の CPU 時間順位や関数単位のホットスポットではない。宣言別の全記録、他カウンタ、arena およびテーブル使用量は [圧縮ログ](../reference/nano-lean/.local/std-v4.34.1.vstats.log.gz) を参照。`gzip -dc` で読める。`/usr/bin/time -v` の原文は [time.txt](../reference/nano-lean/.local/std-v4.34.1.time.txt)、標準出力は [stdout.txt](../reference/nano-lean/.local/std-v4.34.1.stdout.txt)（0 bytes）。

## perf による CPU サンプリング

上の集計後、ユーザーが権限設定を変更し、`kernel.perf_event_paranoid=2` の状態で同じ入力を再検査した。最初に試した `cpu-clock:u` は `PMU Hardware doesn't support sampling/overflow-interrupts` で記録開始前に失敗したため、ハードウェア `cycles:u` を使用した。`NL_VSTATS` は無効だが、実行バイナリ自体は `vstats` feature 付きの同一 build である。

```sh
env -u NL_VSTATS LC_ALL=C perf record -F 99 \
  --call-graph dwarf,8192 -e cycles:u \
  -o .local/std-v4.34.1.perf.data -- \
  /usr/bin/time -v -o .local/std-v4.34.1.perf-time.txt \
  target/release/nl-fast -j 1 .local/std-v4.34.1.ndjson \
  >.local/std-v4.34.1.perf-stdout.txt 2>.local/std-v4.34.1.perf-stderr.txt

perf report -i .local/std-v4.34.1.perf.data --stdio --no-children \
  --sort dso,symbol --percent-limit 0.5 \
  >.local/std-v4.34.1.perf-report.txt
```

| 指標 | 実測 |
|---|---:|
| `perf record` 終了コード / checker 終了コード | 0 / 0 |
| 検査宣言 / 失敗 / fallback | 100,829 / 0 / 0 |
| import / checker 表示の検査時間 | 347.56 ms / 5.62 s |
| wall time / user CPU / system CPU | 5.98 s / 5.93 s / 0.09 s |
| 最大 RSS | 646,512 KiB |
| 記録サンプル / lost samples | 632 / 0 |
| 生データ | 5,443,724 bytes |

混在 CPU のイベントは `armv8_pmuv3_0/cycles/u` 28 サンプルと `armv8_pmuv3_1/cycles/u` 604 サンプルに分かれる。以下は後者の **self overhead** 上位であり、前者を合算していない。各割合はサンプリングされた cycle period の推定割合であって関数単体の確定時間ではない。

| 関数 | self overhead |
|---|---:|
| `value_checker::Vc::infer_slow` | 13.64% |
| `value_checker::Vc::eval_compound` | 12.46% |
| `value_checker::Vc::neu` | 8.37% |
| `value_checker::Vc::apply` | 8.37% |
| `value_checker::Vc::inst` | 7.47% |
| `value_checker::Vc::eval_miss` | 7.16% |

前者の 28 サンプルでは `Importer::apps` 57.06%、`Importer::do_num` 42.45% だった。サンプル数が少なく、CPU 移動や import に偏った結果として扱う。各 PMU の全表示と call graph は [self report](../reference/nano-lean/.local/std-v4.34.1.perf-report.txt) と [children report](../reference/nano-lean/.local/std-v4.34.1.perf-callers.txt)、後から再集計できる [perf.data](../reference/nano-lean/.local/std-v4.34.1.perf.data)、計測原文は [time](../reference/nano-lean/.local/std-v4.34.1.perf-time.txt) と [stderr](../reference/nano-lean/.local/std-v4.34.1.perf-stderr.txt) を参照。

`perf` はユーザー空間のみを記録し、gzip 等はこの実行に含めない。children report では主要な value checker 関数で children と self の値が同じで、呼び出し元の十分な復元が得られていない例がある。低サンプル数、CPU 固定なし、cold/warm cache や CPU 周波数の変動、`perf` と feature の計測負荷があるため、数値は最適化効果の証明ではない。
