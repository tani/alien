# Mathlib 全体の検査時間と CPU プロファイル

Mathlib 全体を物理コア 1 個で検査した結果、klean は 111.21 秒、nano-lean は 75.85 秒だった。両方とも全件を受理した。

## 物理コア 1 個での比較

Linux AArch64 の Cortex-X925（CPU 8）にプロセス全体を固定し、両方の検査ワーカーを 1 個にした。SBCL は `GC_THREADS=0` で補助 GC ワーカーを無効化した。nano-lean は `--import-threads 1`、`RAYON_NUM_THREADS=1`、`--no-cache`。各入力で実行順を klean → nano、nano → klean、klean → nano とし、開始から終了までの実時間を計測した。各値は 3 回の中央値で、括弧内は最短から最長まで。読み込みと検査は各チェッカーが報告した区間で、起動と終了の時間は全体のみに含む。

| 入力 | チェッカー | 全体（秒） | 読み込み（秒） | 検査（秒） | 最大 RSS（GiB） |
|---|---|---:|---:|---:|---:|
| Mathlib | klean | 111.21（110.97–111.68） | 7.94 | 102.45 | 10.77 |
| Mathlib | nano-lean | 75.85（75.63–76.15） | 10.64 | 64.94 | 4.98 |
| Std | klean | 9.42（9.42–9.43） | 0.79 | 8.39 | 2.36 |
| Std | nano-lean | 6.20（6.14–6.23） | 0.46 | 5.73 | 0.58 |

Mathlib は 729,263 定数、Std は 100,829 定数を全実行で受理し、nano-lean の fallback は全回 0 件。Mathlib の全体時間は klean が nano-lean の 1.47 倍、Std は 1.52 倍だった。以下のコマンドで同じ条件を再現できる。

```sh
input=/path/to/mathlib.ndjson
nano=reference/nano-lean/target/release/nl-fast
GC_THREADS=0 taskset -c 8 /usr/bin/time -f '%e %U %S %M' build/klean -j 1 "$input"
RAYON_NUM_THREADS=1 taskset -c 8 /usr/bin/time -f '%e %U %S %M' "$nano" --no-cache --import-threads 1 -j 1 "$input"
```

## 入力と最初の最適化版の比較条件

2026-12-03、Mathlib コミット `56a005855ea17e0b0958f73ec801ae140b0a1679` のビルド済み `.olean` から、Lean v4.35.0 と `olean-export` 0.6.0 でルートモジュール `Mathlib` と依存先を一括で書き出した。10,976 モジュール、105,894,256 式の NDJSON は 6,277,074,068 バイトで、SHA-256 は `8f11bb98fc86e8384108aa0b1a3ecfa3c810ac56e5f1bef867f649ce354f44e8`。klean が表示する宣言数の 712,205 には相互帰納型ブロックが含まれ、ブロックに含まれる定数を展開すると両者の件数が一致する。

Linux AArch64 の Cortex-X925（CPU 5–9、15–19）に各プロセスを固定した。klean は SBCL 2.6.4、nano-lean は v0.4.4 の release 版 `nl-fast --no-cache`。ページキャッシュが温まった状態で、各計測は新しいプロセスで実行した。時間比較ではプロファイラを無効にした。nano-lean の fallback は全件の各回で 0 件だった。

| 入力 | ワーカー | klean 実時間 | nano-lean 実時間 | klean / nano-lean |
|---|---:|---:|---:|---:|
| Mathlib v4.35.0 用エクスポート | 1 | 204.46 秒 | 74.16 秒 | 2.76 |
| 同上 | 8 | 68.57 秒（67.34–70.33） | 21.30 秒（21.09–22.58） | 3.22 |
| Std v4.34.1 | 1 | 7.58 秒（6.99–7.96） | 5.85 秒（4.88–6.29） | 1.30 |
| 同上 | 8 | 2.27 秒（2.27–2.32） | 1.36 秒（1.34–1.40） | 1.67 |

この表は環境付きの項を直接比較する変更を加える前の測定で、1 ワーカーにも 10 コアへの実行許可があった。Mathlib の 1 ワーカーは各 1 回。他は各 3 回の中央値と範囲。Mathlib の 8 ワーカーのうち同じ順番で記録が残る 2 組では、klean の読み込みが 10.74–10.92 秒、検査が 55.69–56.68 秒、nano-lean の読み込みが 9.93–9.94 秒、検査が 10.84–11.04 秒だった。最大 RSS はそれぞれ 13.84–14.10 GiB と 5.36–5.50 GiB。Std は全 100,829 定数を検査した別入力である。

## Mathlib で見つかった処理

- 全件を通過する中間版の klean を 1 ワーカーの `sb-sprof` で計測した。2 ms 間隔の 118,444 サンプル中、`MK-APP` の自己時間は 38.5%、`STAB-GET` は 9.5% だった。呼び出し先を含めると、`MATERIALIZE`、`INSTANTIATE-LPARAMS`、`INSTANTIATE-SLICE` の各再帰関数はそれぞれ 26.0%、25.0%、24.9% を占めた。包括比率は重複する。以前の Std 計測では `MK-APP` の自己時間は 20.6% だった。[Std の計測結果](klean-std-profile.md)
- nano-lean を同じ Mathlib 入力で 1 ワーカーの `perf record` にかけると、ユーザー空間サイクルの自己比率は `infer_slow` 13.21%、`eval_compound` 12.07%、`eval_miss` 9.41%、`neu` 8.68% だった。異なるプロファイラのサンプル数は直接比較していない。
- klean で特に時間がかかった代数幾何と線形代数の 4 宣言だけを、依存関係を読み込んだ状態で再検査した。全件が通るようになった最初の版では検査に 19.68 秒。宣言内で確定した不一致を再利用し、同じ定義の適用を比較するときは本体で使用する引数だけを具体化することで、この段階の版では 8.15 秒になった。同じ 4 宣言を同じ CPU 0–2 の 1 ワーカーで検査した nano-lean は 12.77 ms だった。
- この 4 宣言をこの段階の版の `sb-profile` で数えると、`MK-APP` は 96,017,439 回、`MATERIALIZE` は 2,048,031 回呼ばれた。計測器自身の推定負荷は 73.75 秒なので、この実行時間は速度比較から除いた。引数の先行比較を長く許す試作は 4 宣言を 0.47 秒で検査したが、別の定理で先行比較が長引いた。
- とくに `AffineTransitionLimit` の `exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_isAffine` では、変更前の再帰的な `MATERIALIZE` に包括サンプルの 86.9% が集中した。環境付きの項からコンストラクタや射影を直接評価し、同じ定義の引数を先に比較する回数に上限を設けた。上限に達したら通常の定義展開で判定を続ける。この定理単独の検査は CPU 8 の 1 ワーカーで 35.39 秒から 1.95 秒になった。
- 入力では、定型の JSON キーをワード単位で照合し、数字を最大 8 桁まとめて読むようにした。逆アセンブルで AArch64 のロードを確認した。SBCL の optimization note でバッファのポインタを行ごとにボックス化していた箇所を特定し、固定したバッファから行の処理内でアドレスを取得する形に変えた。CPU 14 で Std を読み込みだけ 5 回ずつ交互に測ると、読み込み中央値は 2.00 秒から 1.68 秒になった。

その後、同じ項と一致する代入環境から得た結果を再利用し、適用の引数を環境付きのまま比較できるようにした。引数の型が構文から命題だと確認できるときは証明無関係性を適用する。この判定では証明の型を決める前の引数が等しいことも検査する。4 宣言の `sb-profile` 計測で、`MK-APP` は 96,017,439 回から 943,570 回、`MATERIALIZE` は 2,048,031 回から 55,510 回になった。

この変更後の全件 `sb-sprof`（1 検査ワーカー、64,586 サンプル）では `MK-APP` の自己時間は 30.1%、`MATERIALIZE-BODY` の再帰関数は包括 7.7% だった。代わって、束縛変数の代入と宇宙パラメータの代入の再帰関数が包括 30.8% と 35.3% を占めた。その結果を受けて、宇宙パラメータを置き換えても子が変化しない式は元のノードを返し、変更された適用式は定数単位の実体化キャッシュに保持できる場合に直接構築した。CLI の読み込みにはプロセスの終了まで存続する arena を使う。冒頭の物理コア 1 個の表はこれらを含む版の数値である。

## 全件を比較可能にした修正

出発点の klean（`1753f48`）は `CategoryTheory.ObjectProperty.strictMap` などを拒否し、さらにワーカーの arena の拡張上限に達して停止した。この版の完走時間はない。帰納型の引数を調べる際に型を弱頭正規形まで簡約し、入れ子の帰納型の再帰子では major premise の型から対象の帰納型を取得するようにした。ワーカーは入力済みの式と宇宙レベルの表を読み取り共有し、追加分を自分の表に保持する。大きな宣言が arena のしきい値を超えると、その宣言を GC 管理ヒープで最初から検査する。

回帰テストには、別名の展開で関数型が現れる帰納型と、入れ子の再帰子が構造体の η 等価性を必要とする定理を追加した。`make test` で判定フィクスチャ 37/37 件が一致し、不正な変異 40/40 件を拒否した。追加の 2 入力では同じ命題の証明を置換した宣言の受理と、型を決めるデータ引数を変更した宣言の拒否が nano-lean と一致した。

## 再測定

上記コミットの Mathlib をビルドし、そのパッケージ環境で次を実行する。`olean-export` は Lean v4.35.0 対応版を使用し、実行ファイルと出力先には絶対パスを渡す。

```sh
lake env /path/to/olean-export -j 8 --rss Mathlib -o /path/to/mathlib.ndjson
```

klean リポジトリでの時間計測とプロファイル取得は次のとおり。

```sh
make build
input=/path/to/mathlib.ndjson
nano=reference/nano-lean/target/release/nl-fast
cpus=5-9,15-19
mkdir -p out
for j in 1 8; do
  taskset -c "$cpus" /usr/bin/time -f '%e %M' build/klean -j "$j" "$input"
  taskset -c "$cpus" /usr/bin/time -f '%e %M' "$nano" --no-cache -j "$j" "$input"
done
taskset -c "$cpus" build/klean --profile out/mathlib.sprof "$input"
taskset -c 8 perf record -F 499 -e cycles:u -o out/mathlib.perf -- "$nano" --no-cache -j 1 "$input"
perf report -i out/mathlib.perf --stdio --no-children
make test
```

4 宣言の名前は `AlgebraicGeometry.morphismRestrict_app`、`AlgebraicGeometry.Scheme.PartialMap.equiv.trans`、`AlgebraicGeometry.Scheme.isCoverDense_toOver_Spec`、`LinearMap.lTensor_tensor`。小さい入力を作る際は各宣言を `olean-export -c` で指定する。検査時には klean は `--only NAME` を繰り返し、nano-lean は同じ名前を 1 行に 1 件ずつ書いたファイルを `--only FILE` に渡す。
