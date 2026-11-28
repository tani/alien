# clean の性能プロファイル

対象コミットは `cf00fb8658a3459b195d1fc4b8e23e05ed2b809a`（`perf(arena): add a tuned build and official comparison`）。2026年11月29日（JST）に、このコミットの `git archive` からビルドした。

| 項目 | 計測条件 |
| --- | --- |
| 入力 | Arena 2026-09 のキャッシュ済み配布アーカイブ193件（通常170件、性能23件） |
| アーカイブの SHA-256 | `98a69742b538296c5f413d0527dfeef8c4d1815fe64b12c8623cd33de63bee0d` |
| 環境 | Ubuntu 24.04.5 LTS、AArch64、Cortex-X925 |
| `clean` | GHC 9.10.3、Cabal 3.14.2.0、LLVM 15.0.7、Clang 18.1.3 |
| ビルド・GC | `cabal build exe:clean -O2 -farena`、`-fllvm`、`-H256m` |
| 比較対象 | Lean v4.35.0 `leanchecker --from-export`（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`） |

## Arena の実行時間

両チェッカーを論理CPU 5–8に固定し、4並列で各プロファイルを2回ずつ実行した。表は通常・性能の各実行にかかった実時間（秒）で、キャッシュからの入力展開、プロセス起動、検査を含む。各回で両チェッカーが193件を期待どおりに判定し、タイムアウトは0件だった。

| チェッカー | 通常1回目 | 性能1回目 | 通常2回目 | 性能2回目 | 193件の平均 | 公式比 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `clean` | 0.59 | 31.43 | 0.60 | 32.33 | **32.475** | **1.26倍** |
| Lean 標準 | 1.44 | 24.65 | 1.51 | 23.75 | **25.675** | 1.00倍 |

## CPU とメモリ

Arena 用バイナリで193件を別途実行し、各プロセスの GHC RTS 統計と GNU `time` の最大 RSS を取得した。CPU時間と割り当てはケースごとの合計、最大生存量と最大 RSS は単一ケースの最大値。最大生存量は GHC が major GC 時に観測したヒープの生存データ量。GC 比率の分母は RTS の総CPU時間。 [GHC の RTS 統計仕様](https://downloads.haskell.org/ghc/9.10.3/docs/users_guide/runtime_control.html#rts-options-to-produce-runtime-statistics)

| ケース群 | 件数 | CPU時間（秒） | GC CPU（秒） | GC 比率 | 割り当て（GiB） | 最大生存量（MiB） | 最大 RSS（MiB） |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 通常 | 170 | 0.877 | 0.293 | 33.37% | 1.48 | 15.3 | 273.7 |
| 性能 | 23 | 90.081 | 14.097 | 15.65% | 502.96 | 2307.3 | 5030.9 |
| 全体 | 193 | 90.958 | 14.389 | 15.82% | 504.45 | 2307.3 | 5030.9 |

| CPU時間の上位ケース | CPU時間（秒） | GC CPU（秒） | 割り当て（GiB） | 最大生存量（MiB） | 最大 RSS（MiB） |
| --- | ---: | ---: | ---: | ---: | ---: |
| `good/perf/magma-list-deep-n36` | 27.27 | 0.72 | 212.00 | 43.8 | 277.1 |
| `good/perf/fueled-chain` | 22.43 | 0.37 | 119.22 | 3.9 | 273.1 |
| `good/perf/magma-list-pair-n21` | 16.59 | 8.54 | 52.02 | 2307.3 | 5030.9 |
| `bad/perf/refute-cheap-last` | 12.25 | 3.02 | 64.81 | 21.5 | 288.0 |
| `good/perf/grind-ring-5` | 4.52 | 0.29 | 17.66 | 58.7 | 275.9 |

`magma-list-deep-n36` と `fueled-chain` が総CPU時間の54.6%を占めた。最大 RSS は `magma-list-pair-n21` の4.91 GiBで、このケースではCPU時間の51.5%をGCに使った。

## 関数別プロファイル

同じコミットを GHC の late cost centre 有効で別途ビルドし、4件を1ケース1コアで計測した。以下の比率は子のコストセンターを除いた各項目自身の値。関数名はソース上の名前で示し、特化版の値は該当するコストセンターに対応する。 [GHC のプロファイル仕様](https://downloads.haskell.org/ghc/9.10.3/docs/users_guide/profiling.html)

| ケース | CPUサンプル時間（秒） | CPU時間の上位 | 割り当ての上位 |
| --- | ---: | --- | --- |
| `magma-list-deep-n36` | 51.25 | `under` の特化版 28.9%、`headStep` 27.0% | `form` の特化版 36.8%、`under` の特化版 23.6% |
| `fueled-chain` | 40.07 | `trie` 20.8%、`lookupTrie` 10.0% | `trie` 26.0%、`form` 11.8% |
| `refute-cheap-last` | 16.09 | `headStep` 28.1%、`under` の特化版 26.2% | `form` の特化版 39.9%、`under` の特化版 26.7% |
| `grind-ring-5` | 7.76 | `Name` の順序比較 16.6%、`under` の特化版 15.8% | `form` の特化版 23.6%、`under` の特化版 17.5% |

最大 RSS を記録した `magma-list-pair-n21` では、Arena 用バイナリでクロージャ種別のヒーププロファイルも採った。この別実行の最大サンプルは3.25 GiBで、`Expr` が33.8%、`THUNK_2_0` が25.5%、`THUNK` が22.0%、`FApp` が10.4%だった。

## 再現手順と生データ

対象コミットを作業用ディレクトリへ展開し、[README の Arena 計測手順](README.md#arena-の計測)で両チェッカーを実行する。実時間の採取では `python3` の前に `taskset -c 5-8` を置き、通常は `--timeout 40`、性能は `--timeout 80` を指定した。ケース別統計は展開後の入力に対して採取する。

```sh
clean_bin=$(cabal list-bin exe:clean -O2 -farena)
input=.clean-cache/arena-2026-09/good/perf/fueled-chain.ndjson
"$clean_bin" "$input" +RTS -tfueled-chain.rts --machine-readable -RTS

cabal build exe:clean -O2 -farena --enable-profiling \
  --profiling-detail=late --library-profiling-detail=late
prof_bin=$(cabal list-bin exe:clean -O2 -farena --enable-profiling \
  --profiling-detail=late --library-profiling-detail=late)
"$prof_bin" "$input" +RTS -p -pofueled-chain -RTS

"$clean_bin" .clean-cache/arena-2026-09/good/perf/magma-list-pair-n21.ndjson \
  +RTS -hT -i0.25 -pomagma-list-pair-n21 -RTS
```

計測したワークスペースの `.clean-cache/profiles/cf00fb8658a3/` に、各回の実測と判定（`wall/`）、ケース別統計（`rts/summary.json` と `rts/*.rts`）、関数別レポート（`functions/*.prof`）、ヒープサンプル（`heap/magma-list-pair-n21.hp`）を保存した。
