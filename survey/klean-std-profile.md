# Std v4.34.1 の検査時間と CPU プロファイル

2026-12-03 に Std 全体の NDJSON を検査した。変更前の klean はコミット `cd9ffc0` のソースから SBCL 2.6.4 で再ビルドした。比較先は nano-lean v0.4.4 の release 版 `nl-fast`（value checker、`vstats` を含むビルド、計測出力は無効、バイナリの SHA-256 は `647ed43f1b1d80a966d10c7e8252ac37294eb15c86b5e16cacd10643d76bec7a`）。入力の SHA-256 は `8cee2cccd8b5dcc709e5238cbf0b016825ebe4e7b1f8b30430db55c83ae2607f`。[入力の生成条件](nano-lean-std-profile.md)

## 同じワーカー数での比較

Linux AArch64 の Cortex-X925 10 コア（CPU 5–9、15–19）を両方に割り当てた。各回とも新しいプロセスで、起動、読み込み、検査、終了までの壁時計時間を測った。ファイルのページキャッシュは温まっている。nano-lean は `--no-cache`、両者とも全 100,829 定数を検査し、失敗は 0 件、nano-lean の fallback も 0 件だった。`-j` は検査ワーカー数で、SBCL の GC は別スレッドも使用する。

| ワーカー数 | 変更前 klean | 変更後 klean | nano-lean |
|---|---:|---:|---:|
| 1 | 8.569 s（8.505–9.117） | 7.174 s（6.884–7.421） | 4.890 s（4.867–5.945） |
| 8 | 3.791 s（3.729–3.793） | 2.324 s（2.276–2.345） | 1.363 s（1.349–1.373） |

各欄は 3 回の中央値と範囲。順序は「旧・新・nano」「nano・旧・新」「新・nano・旧」。変更後の所要時間は 1 ワーカーで 16.3%、8 ワーカーで 38.7% 短縮した。両ワーカー数とも中央値では nano-lean のほうが速い。ホスト状態による変動があり、先行する別の 3 回では同じ nano-lean バイナリが 1 ワーカーで 7.150–7.719 s だった。

## ボトルネックと変更点

| 1 ワーカー、別実行の `perf stat` | 変更前 klean | 変更後 klean | nano-lean |
|---|---:|---:|---:|
| ユーザー空間サイクル | 37.98 G | 32.45 G | 23.52 G |
| ユーザー空間命令数 | 102.59 G | 79.62 G | 38.63 G |
| minor faults | 498,170 | 598,702 | 2,347 |

- klean の `sb-sprof`（CPU、2 ms 間隔）で自己サンプル比を比較すると、`MK-APP` は 22.5% から 20.6%、`STAB-GET` は 11.0% から 7.7% になった。nano-lean の `perf record`（CPU 8、499 Hz、cycles:u）では `eval_compound` 12.93%、`infer_slow` 12.62%、`neu` 9.05% が上位だった。これらはそれぞれの計測内での割合。
- `DISASSEMBLE` で変更前の `MK-APP` に 64 ビット定数を組み立てる `MOVZ/MOVK` 列と、2 段のハッシュ混合を確認した。子の 32 ビットハッシュ二つから直接合成し、表のスロットには 31 ビットの指紋を格納する。衝突時は両方の子を照合する。SBCL 2.6.4 の同関数は 1,364 bytes から 1,292 bytes になった。
- 適用の先頭部分を検査済みなら、その位置の関数型と代入開始位置を再利用する。型推論のキャッシュには宣言環境と宇宙パラメータの条件を持たせた。短い代入は元の式と実際の引数を照合して再利用する。`INFER-APP` では SBCL の optimization note に出た添字差の整数変換と、スコープを比較する汎用 `EQL` 呼び出しを除いた。
- 変更後に `sb-profile` で全件を別計測すると、`INSTANTIATE-REV` が 10,104,025 回・約 1.66 GB 割り当て、`MATERIALIZE` が 2,781,358 回・約 0.49 GB、`INSTANTIATE-LPARAMS` が 1,137,516 回・約 0.19 GB だった。計測器自身の推定オーバーヘッドは 7.16 秒。通常実行の比較にはこの計測の時間を使用していない。
- λ 本体を開くときに適用ノードのインターンを省く試作では検査だけで 20.78 秒かかった。ノードの共有を維持しながら、型検査時に具体化する代入の回数を減らすことが残る課題である。

## 並列検査と残る差

8 ワーカーでの 3 回では、klean の読み込みは 0.94–0.98 秒、検査は 1.17–1.18 秒。nano-lean の読み込みは 0.34–0.37 秒、検査は 0.97–0.99 秒だった。全体で残る約 0.96 秒の差のうち、約 0.60 秒は読み込みで生じた。

ワーカーごとに SBCL の arena に一時オブジェクトを確保し、使用量が 128 MiB を超えたら宣言の区切りでそのワーカーの表を作り直し、領域を再利用する。エラー文字列は領域の外にコピーする。別実行の最大 RSS は変更前 3.39 GiB、変更後 2.15 GiB だった。領域を再利用しない試作は約 4.73 GiB に達した。

既存の判定フィクスチャは 34/34 件一致し、変異テストは 40/40 件を拒否した。さらに Std の 500、8,000、22,000 番目の定理で証明を型に置換し、8 ワーカーで変更前と同じ 3 宣言だけが失敗することを確認した。領域の寿命を調べる別ビルドでは、ワーカーを 1 つにし、各区間の終了後に full GC と `SB-VM:C-FIND-HEAP->ARENA` を実行した。正しい Std 全体の 29 回の走査で使用済み領域を指す参照は検出されなかった。

残る差に対しては、まず読み込み中の適用ノードの表現を小さくし、同じ入力から作るオブジェクト数と確保バイト数を減らす余地がある。逐次検査では、型の照合時に開いた適用式をすぐ構築する処理が依然として大きい。いずれも全件の判定と時間を別途検証する必要がある。

## 再測定

```sh
make build
input=reference/nano-lean/.local/std-v4.34.1.ndjson
nano=reference/nano-lean/target/release/nl-fast
cpus=5-9,15-19
taskset -c "$cpus" /usr/bin/time -f '%e' build/klean -j 1 "$input"
taskset -c "$cpus" /usr/bin/time -f '%e' "$nano" --no-cache -j 1 "$input"
taskset -c "$cpus" /usr/bin/time -f '%e' build/klean -j 8 "$input"
taskset -c "$cpus" /usr/bin/time -f '%e' "$nano" --no-cache -j 8 "$input"
mkdir -p out
taskset -c "$cpus" build/klean --profile out/klean.sprof "$input"
taskset -c 8 perf record -F 499 -e cycles:u -o out/nano.data -- "$nano" --no-cache -j 1 "$input"
perf report -i out/nano.data --stdio --no-children
taskset -c "$cpus" perf stat -e armv8_pmuv3_1/cycles/u,armv8_pmuv3_1/instructions/u,minor-faults -- build/klean -j 1 "$input"
make test
```

`sb-profile` と逆アセンブルは、上のビルドに使用した SBCL で次を実行する。

```lisp
(require :asdf)
(asdf:load-asd (truename "klean.asd"))
(asdf:load-system :klean)
(disassemble 'klean::mk-app)
(klean::tune-gc)
(sb-profile:profile klean::instantiate-rev klean::materialize klean::instantiate-lparams)
(klean:check-file "reference/nano-lean/.local/std-v4.34.1.ndjson" :jobs 1)
(sb-profile:report)
```
