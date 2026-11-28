---
name: haskell
description: Write, review, refactor, and optimize idiomatic Haskell code using pure functional composition, algebraic laws, minimal dependencies, controlled laziness, explicit sharing, fusion, specialization, and efficient data representations. Use when implementing or improving Haskell programs, libraries, or computational kernels.
---

# Haskell

Write Haskell that expresses what a computation means rather than prescribing an unnecessary sequence of operations. Preserve referential transparency and maximize the opportunities for semantics-preserving transformations, while controlling evaluation and representation costs explicitly where necessary.

## Design principles

- Prefer pure functions and immutable values. Isolate external effects at explicit boundaries.
- Prefer compositional, declarative definitions over manually sequenced operations. Use standard combinators when they express the algorithm clearly and enable optimization.
- Minimize genuine data dependencies. Prefer the weakest sufficient abstraction: `Functor`, `Applicative`, then `Monad`, as appropriate.
- Exploit algebraic laws, including associativity, identity, distributivity, commutativity, idempotence, and homomorphisms, only when valid for the concrete domain.
- Preserve useful laziness and sharing; introduce strictness where deferred computation causes avoidable allocation or retention.
- Eliminate unnecessary intermediate structures through fusion, deforestation, and appropriate traversals.
- Keep semantic abstractions separate from execution strategies. Allow specialization, unboxing, and local mutation without compromising the pure interface.
- Optimize algorithmic complexity before constant factors. Prefer measured performance over assumptions about source-level elegance.

## Pure composition and dependency structure

Prefer:

```haskell
transform = map normalize . filter valid

combine a b = (,) <$> computeA a <*> computeB b
```

Use explicit recursion when it better expresses the algorithm, enables a necessary optimization, or avoids an unsuitable abstraction. Do not force point-free style when named arguments improve clarity or expose sharing. Do not replace a meaningful monadic dependency with an applicative expression.

Use `ApplicativeDo` where appropriate. Applicative structure can expose independent computations, but does not itself guarantee parallel execution. Respect effect ordering and the semantics of the chosen instances.

## Algebraic structure and parallelism

Express reductions with lawful `Semigroup` and `Monoid` instances where appropriate:

```haskell
summarize = foldMap summarizeOne
```

Use associativity to enable balanced reductions and divide-and-conquer algorithms; use commutativity only when reordering operands is valid. With constant-cost combination and efficient partitioning, a balanced reduction can achieve O(n) work and O(log n) span.

- Keep pure functions independently testable and composable.
- Separate logical decomposition from runtime task granularity. Batch small computations to amortize scheduling overhead.
- Use explicit parallel strategies (e.g. `Control.Parallel.Strategies`) and appropriate forcing when profiling identifies useful parallel work.
- Preserve deterministic results where required. Floating-point addition is not associative; reassociation may change numerical results. Account for bottoms and evaluation behavior when applying algebraic rewrites.

GHC does not generally infer algebraic laws from type class constraints or automatically parallelize pure functions.

## Fusion and intermediate allocations

Prefer fusion-friendly producers and consumers:

```haskell
score :: [Int] -> Int
score = sum . map (\x -> x * x) . filter even
```

Use standard list combinators and `vector` operations where suitable. Exploit foldr/build fusion, stream fusion, and library rewrite rules. Avoid unnecessary conversions, intermediate collections, repeated traversals, and materialization.

Combine traversals when doing so reduces work without damaging laziness, sharing, or locality. Do not assume fusion succeeds: inspect rule firings and optimized Core. Avoid custom `RULES` unless their semantic validity (including strictness) and termination are justified.

## Laziness, sharing, and memoization

Use laziness for demand-driven computation, streaming, short-circuiting, and incremental construction. Do not eagerly evaluate values that may never be needed.

Bind expensive repeated computations explicitly:

```haskell
compute x = let y = expensive x in combineResults y y
```

Call-by-need shares a thunk; it does not provide general memoization by argument. Repeated syntactically identical calls are not guaranteed to share their results.

For overlapping subproblems, choose explicit memoization, dynamic programming, memo tries, arrays, maps, or hash-consing as appropriate. Bound cache lifetimes or sizes when necessary. Avoid retaining large inputs through closures or keeping shared intermediates alive longer than needed.

Sharing, fusion, and recomputation can conflict: select the strategy that minimizes measured total work and memory usage.

## Controlled strictness

Keep demand-driven interfaces lazy where beneficial and make hot computational kernels strict where justified.

```haskell
import Data.List (foldl')

total :: [Int] -> Int
total = foldl' (+) 0
```

- Use `foldl'` for strict finite accumulations; use `foldr` for productive or short-circuiting consumers where appropriate.
- Remember that `foldl'`, bang patterns, and `seq` force only weak head normal form (WHNF). Use strict fields or targeted deeper evaluation for nested accumulators.
- Apply `BangPatterns`, strict fields, `StrictData`, `UNPACK`, and `deepseq` selectively. Avoid blanket forcing that destroys useful laziness or increases residency.
- Evaluate parallel tasks to the depth needed to perform meaningful work.

Preserve termination and productivity when changing evaluation strategy.

## Representation and local mutation

Choose data structures based on access patterns, asymptotic costs, allocation, and locality:

| Representation | Typical use |
|---|---|
| List | Lazy sequential processing and productive recursion |
| Boxed Vector | Indexed collections of general values |
| Unboxed Vector | Dense supported primitive or composite values |
| Storable Vector | Foreign-memory interoperability |
| ByteArray | Low-level packed memory |
| IntMap / Map | Sparse integer / ordered keys |
| Seq | Efficient operations at both ends and concatenation |

Prefer packed representations for dense numeric kernels. Consider structure-of-arrays layouts when appropriate for locality, SIMD, or GPU execution. Avoid repeated indexing into linked lists and repeated left-associated list concatenation.

Use `ST` and mutable arrays or vectors for algorithms that benefit from in-place updates, while maintaining a pure external interface:

```haskell
import Control.Monad.ST (runST)
import qualified Data.Vector.Unboxed as V
import qualified Data.Vector.Unboxed.Mutable as M

incrementFirst :: V.Vector Int -> V.Vector Int
incrementFirst xs = runST $ do
  ys <- V.thaw xs
  if M.null ys then pure () else M.modify ys (+ 1) 0
  V.unsafeFreeze ys
```

Use unsafe freezing only when ownership guarantees that the mutable vector is never subsequently mutated. Prefer safe operations by default; do not use `unsafePerformIO` as a routine optimization.

## Specialization and compiler optimization

Retain useful polymorphism in interfaces, but enable elimination of runtime abstraction overhead in hot paths.

```haskell
dot :: Num a => [a] -> [a] -> a
dot xs ys = sum (zipWith (*) xs ys)
{-# SPECIALIZE dot :: [Double] -> [Double] -> Double #-}
```

Use `INLINE`, `INLINABLE`, and `SPECIALIZE` selectively, based on evidence. Consider worker/wrapper transformation, demand analysis, dictionary elimination, unboxing, and cross-module optimization. Avoid indiscriminate inlining, which may increase code size, duplicate work, or interfere with fusion.

## Verification workflow

1. Establish a correct, idiomatic baseline and test edge cases, invariants, and relevant algebraic laws.
2. Identify algorithmic bottlenecks and representative workloads.
3. Compile with optimization (typically `-O2` for performance investigations).
4. Measure runtime, allocation, GC, and residency. Use Criterion or tasty-bench for reproducible benchmarks. Force results to the appropriate depth and distinguish setup from measured computation.
5. Inspect optimized Core and rewrite rule firings to verify the intended transformation:

   ```sh
   ghc -O2 -ddump-simpl -ddump-rule-firings -dsuppress-all Main.hs
   ghc -O2 -rtsopts Main.hs
   ./Main +RTS -s -RTS
   ```

6. If necessary, inspect STG, heap profiles, eventlogs, and parallel scaling. Compare equivalent workloads and compiler settings.
7. Retain an optimization only when it preserves the intended semantics and has a justified benefit. Report actual measurements separately from expected improvements.

## Review checklist

Before delivering Haskell code, check:

- Are effects isolated and dependencies minimal?
- Is the algorithm asymptotically appropriate?
- Can standard combinators express the computation clearly and enable fusion?
- Are algebraic rewrites valid for the actual types and evaluation semantics?
- Are repeated expensive computations shared or deliberately recomputed?
- Can thunk buildup, retained closures, or excessive materialization be avoided?
- Is the data representation appropriate for the hot path?
- Can runtime abstraction overhead be eliminated by specialization?
- Is local mutation or explicit parallelism justified by the workload?
- Have correctness and performance claims been verified, or clearly marked as unverified?

## Governing rule

Maximize semantic freedom while minimizing actual work, dependency depth, allocation, and memory traffic. Purity, laziness, abstraction, and parallelism are tools, not performance guarantees. Prefer the simplest correct implementation that satisfies the measured requirements.
