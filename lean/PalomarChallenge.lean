/-
  PalomarChallenge.lean
  Standalone zero-Mathlib Lean 4.35.0 formal challenge specifying 33 pure
  graph-theory structural obstruction theorems on `FinGraph n` for Case I_3-(17, 0)
  Branch 3 Buckets 1 and 2 from the companion Zenodo preprint on 10-chromatic
  biplanar graphs on n = 20 vertices (C_27b).

  Note on scope: biplanarity (thickness 2), C_27b itself, and the cited
  Gallai (1963) / Kostochka-Yancey (2014) lower-bound theorems (encoded via
  `kyLB` and `GALLAI_TBL_8_14`) are not formalized in Lean.

  Companion Zenodo archive: https://doi.org/10.5281/zenodo.25247767
-/
module

@[expose] public section

namespace C27bEarthMoonN20

-- ============================================================================
-- 1. FINITE COUNTING, SIMPLE GRAPHS, COLORING & VERTEX-CRITICALITY
-- ============================================================================

def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if p ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + countFin (fun i => p i.succ)

/-- A finite simple undirected graph on `Fin n` with decidable adjacency. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u, adj u u = false
  symm : ∀ u v, adj u v = adj v u

def ProperColoring {n : Nat} (G : FinGraph n) (k : Nat) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

def Colorable {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ProperColoring G k c

def SubgraphColorable {n : Nat} (G : FinGraph n) (V : Fin n → Bool) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, V u = true → V v = true → G.adj u v = true → c u ≠ c v

def VertexCritical {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ¬ Colorable G (k - 1) ∧ ∀ w : Fin n, SubgraphColorable G (fun z => z != w) (k - 1)

def IsUniversal {n : Nat} (G : FinGraph n) (u : Fin n) : Prop :=
  ∀ z : Fin n, z ≠ u → G.adj u z = true

def deg {n : Nat} (G : FinGraph n) (u : Fin n) : Nat :=
  countFin (fun v => G.adj u v)

def degIn {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (u : Fin n) : Nat :=
  countFin (fun v => S v && G.adj u v)

def IsIndepTriple {n : Nat} (G : FinGraph n) (a b c : Fin n) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.adj a b = false ∧ G.adj b c = false ∧ G.adj a c = false

def tripleMask {n : Nat} (a b c : Fin n) : Fin n → Bool :=
  fun x => x != a && x != b && x != c

def SatisfiesCorE1 (G : FinGraph 20) : Prop :=
  ∀ a b c : Fin 20, IsIndepTriple G a b c →
    ∀ z : Fin 20, z ≠ a → z ≠ b → z ≠ c → 8 ≤ degIn G (tripleMask a b c) z

-- ============================================================================
-- 2. C_5-BLOWUP DIHEDRAL CANONICALIZATION & BUCKET 1 WITNESS INTERFACE
-- ============================================================================

def tupleLt (a b : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a0, a1, a2, a3, a4) := a
  let (b0, b1, b2, b3, b4) := b
  if a0 != b0 then a0 < b0
  else if a1 != b1 then a1 < b1
  else if a2 != b2 then a2 < b2
  else if a3 != b3 then a3 < b3
  else a4 < b4

def tupleMin (a b : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  if tupleLt a b then a else b

def canon5 (t : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (a, b, c, d, e) := t
  let r0 := (a, b, c, d, e)
  let r1 := (b, c, d, e, a)
  let r2 := (c, d, e, a, b)
  let r3 := (d, e, a, b, c)
  let r4 := (e, a, b, c, d)
  let f0 := (e, d, c, b, a)
  let f1 := (d, c, b, a, e)
  let f2 := (c, b, a, e, d)
  let f3 := (b, a, e, d, c)
  let f4 := (a, e, d, c, b)
  tupleMin r0 (tupleMin r1 (tupleMin r2 (tupleMin r3 (tupleMin r4
    (tupleMin f0 (tupleMin f1 (tupleMin f2 (tupleMin f3 f4))))))))

def BLOWUPS_26 : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (1,1,1,7,7), (1,1,2,7,6), (1,1,3,7,5), (1,1,4,7,4),
    (1,2,6,6,2), (1,2,5,6,3), (1,2,4,6,4), (1,2,3,6,5), (1,3,5,5,3),
    (1,2,2,6,6), (2,2,2,5,6), (2,2,3,5,5), (2,2,3,6,4), (2,2,4,5,4),
    (1,3,4,5,4), (2,3,4,5,3),
    (2,3,3,5,4), (2,3,4,4,4), (3,3,3,4,4),
    (1,3,3,5,5), (2,3,2,5,5), (2,3,3,4,5), (3,3,3,3,5), (3,3,4,3,4),
    (1,4,4,4,4), (2,4,3,4,4) ]

def CANON_26 : List (Nat × Nat × Nat × Nat × Nat) :=
  BLOWUPS_26.map canon5

def isValidBlowup (t : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (n0, n1, n2, n3, n4) := t
  (n0 + n1 + n2 + n3 + n4 == 17) &&
  (n0 + n2 ≤ 8) && (n1 + n3 ≤ 8) && (n2 + n4 ≤ 8) && (n3 + n0 ≤ 8) && (n4 + n1 ≤ 8)

structure B3B1Witness where
  eH : Nat
  w0 : Nat
  w1 : Nat
  w2 : Nat
  isC5Hom : Bool
  parts : Nat × Nat × Nat × Nat × Nat
  h_ky : 71 ≤ eH
  h_w0 : 9 ≤ w0
  h_w01 : w0 ≤ w1
  h_w12 : w1 ≤ w2
  h_bud : eH + w0 + w1 + w2 ≤ 108
  h_c5_blowup : isC5Hom = true →
    let (n0, n1, n2, n3, n4) := parts
    n0 + n1 + n2 + n3 + n4 = 17 ∧
    n0 + n2 ≤ 8 ∧ n1 + n3 ≤ 8 ∧ n2 + n4 ≤ 8 ∧ n3 + n0 ≤ 8 ∧ n4 + n1 ≤ 8

-- ============================================================================
-- 3. RECURSIVE GALLAI (1963) + KOSTOCHKA-YANCEY (2014) PEEL TABLE & BOUNDS
-- ============================================================================

def kyLB (k n : Nat) : Nat :=
  let num := (k + 1) * (k - 2) * n - k * (k - 3)
  let den := 2 * (k - 1)
  (num + den - 1) / den

def optMin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

def gallaiStep (lookup : Nat → Nat → Option Nat) (k n : Nat) : Option Nat :=
  if k == 0 then none
  else if k == 1 then if n == 1 then some 0 else none
  else if k == 2 then if n == 2 then some 1 else none
  else if n < k || n == k + 1 then none
  else if n == k then some (k * (k - 1) / 2)
  else if k == 3 then if n % 2 == 1 then some n else none
  else if n ≤ 2 * k - 2 then
    (List.range (k - 1)).foldl (fun acc i =>
      let k1 := i + 1
      let k2 := k - k1
      (List.range (n + 1)).foldl (fun acc2 n1 =>
        if n1 < k1 || n < n1 + k2 then acc2
        else
          let n2 := n - n1
          match lookup k1 n1, lookup k2 n2 with
          | some e1, some e2 => optMin acc2 (some (e1 + e2 + n1 * n2))
          | _, _ => acc2
      ) acc
    ) none
  else
    some (kyLB k n)

def tblLookup (rows : List (List (Option Nat))) (k n : Nat) : Option Nat :=
  match rows[k]? with
  | none => none
  | some row => (row[n]?).join

def buildGallaiTable (kMax nMax : Nat) : List (List (Option Nat)) :=
  (List.range (kMax + 1)).foldl (fun rows k =>
    let newRow := (List.range (nMax + 1)).map (fun n => gallaiStep (tblLookup rows) k n)
    rows ++ [newRow]
  ) []

def GALLAI_TBL_8_14 : List (List (Option Nat)) := buildGallaiTable 8 14

def gallaiMinE (k n : Nat) : Option Nat :=
  tblLookup GALLAI_TBL_8_14 k n

def extraEdgeLB14 (r : Nat) : Nat :=
  let t := 14 - r
  5 * t - t * (t - 1) / 2

-- ============================================================================
-- 4. GRAPH-LEVEL INFRASTRUCTURE: EDGE COUNTS, SUBGRAPHS, C_5-BLOWUPS, K_5∨C_5
-- ============================================================================

def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

/-- Twice the number of edges (`∑_u deg_G(u)`). -/
def edgeCount2 {n : Nat} (G : FinGraph n) : Nat :=
  sumFin (fun u => deg G u)

/-- Exact edge count `e(G)` (`(∑_u deg_G(u)) / 2`). -/
def edgeCount {n : Nat} (G : FinGraph n) : Nat :=
  edgeCount2 G / 2

/-- Induced subgraph of `G` on the image of `emb : Fin m → Fin n`. -/
def induce {m n : Nat} (G : FinGraph n) (emb : Fin m → Fin n) : FinGraph m where
  adj i j := G.adj (emb i) (emb j)
  loopless i := G.loopless (emb i)
  symm i j := G.symm (emb i) (emb j)

/-- Relabeled graph along a bijection `σ : Fin n → Fin n`. -/
def permGraph {n : Nat} (G : FinGraph n) (σ : Fin n → Fin n) : FinGraph n :=
  induce G σ

/-- `emb : Fin 17 → Fin 20` embeds `V(G) \ {v0, v1, v2}` injectively. -/
def IsTripleComplement (v0 v1 v2 : Fin 20) (emb : Fin 17 → Fin 20) : Prop :=
  (∀ i j : Fin 17, emb i = emb j → i = j) ∧
  (∀ i : Fin 17, emb i ≠ v0 ∧ emb i ≠ v1 ∧ emb i ≠ v2)

/-- `emb : Fin 14 → Fin 17` embeds `V(H) \ {w0, w1, w2}` injectively. -/
def IsTripleComplement17 (w0 w1 w2 : Fin 17) (emb : Fin 14 → Fin 17) : Prop :=
  (∀ i j : Fin 14, emb i = emb j → i = j) ∧
  (∀ i : Fin 14, emb i ≠ w0 ∧ emb i ≠ w1 ∧ emb i ≠ w2)

/-- Independence number upper bound `α(G) ≤ 3` (no independent 4-set). -/
def IndepAtMost3 {n : Nat} (G : FinGraph n) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.adj a b = true ∨ G.adj a c = true ∨ G.adj a d = true ∨
    G.adj b c = true ∨ G.adj b d = true ∨ G.adj c d = true

/-- Independence number upper bound `α(H) ≤ 2` (no independent triple). -/
def IndepAtMost2 {n : Nat} (H : FinGraph n) : Prop :=
  ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
    H.adj a b = true ∨ H.adj a c = true ∨ H.adj b c = true

/-- No 9-clique inside `H` (e.g. holds for all biplanar graphs since thickness(K_9) = 3). -/
def CliqueFree9 (H : FinGraph 17) : Prop :=
  ¬ ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 17,
    a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧ a0 ≠ a6 ∧ a0 ≠ a7 ∧ a0 ≠ a8 ∧
    a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧ a1 ≠ a6 ∧ a1 ≠ a7 ∧ a1 ≠ a8 ∧
    a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧ a2 ≠ a6 ∧ a2 ≠ a7 ∧ a2 ≠ a8 ∧
    a3 ≠ a4 ∧ a3 ≠ a5 ∧ a3 ≠ a6 ∧ a3 ≠ a7 ∧ a3 ≠ a8 ∧
    a4 ≠ a5 ∧ a4 ≠ a6 ∧ a4 ≠ a7 ∧ a4 ≠ a8 ∧
    a5 ≠ a6 ∧ a5 ≠ a7 ∧ a5 ≠ a8 ∧
    a6 ≠ a7 ∧ a6 ≠ a8 ∧
    a7 ≠ a8 ∧
    H.adj a0 a1 = true ∧ H.adj a0 a2 = true ∧ H.adj a0 a3 = true ∧ H.adj a0 a4 = true ∧
    H.adj a0 a5 = true ∧ H.adj a0 a6 = true ∧ H.adj a0 a7 = true ∧ H.adj a0 a8 = true ∧
    H.adj a1 a2 = true ∧ H.adj a1 a3 = true ∧ H.adj a1 a4 = true ∧ H.adj a1 a5 = true ∧
    H.adj a1 a6 = true ∧ H.adj a1 a7 = true ∧ H.adj a1 a8 = true ∧
    H.adj a2 a3 = true ∧ H.adj a2 a4 = true ∧ H.adj a2 a5 = true ∧ H.adj a2 a6 = true ∧
    H.adj a2 a7 = true ∧ H.adj a2 a8 = true ∧
    H.adj a3 a4 = true ∧ H.adj a3 a5 = true ∧ H.adj a3 a6 = true ∧ H.adj a3 a7 = true ∧
    H.adj a3 a8 = true ∧
    H.adj a4 a5 = true ∧ H.adj a4 a6 = true ∧ H.adj a4 a7 = true ∧ H.adj a4 a8 = true ∧
    H.adj a5 a6 = true ∧ H.adj a5 a7 = true ∧ H.adj a5 a8 = true ∧
    H.adj a6 a7 = true ∧ H.adj a6 a8 = true ∧
    H.adj a7 a8 = true

def c5Adj (a b : Fin 5) : Bool :=
  (a.val + 1) % 5 == b.val || (b.val + 1) % 5 == a.val

/-- Graph homomorphism from the complement `H̄` to `C_5` (non-edges map to `C_5` edges). -/
def IsCoC5Hom (H : FinGraph 17) (f : Fin 17 → Fin 5) : Prop :=
  ∀ u v : Fin 17, u ≠ v → H.adj u v = false → c5Adj (f u) (f v) = true

/-- Complete co-`C_5`-blowup: non-edges of `H` are exactly the `C_5` edge pairs under `f`. -/
def IsCompleteCoC5Blowup (H : FinGraph 17) (f : Fin 17 → Fin 5) : Prop :=
  ∀ u v : Fin 17, u ≠ v → (H.adj u v = false ↔ c5Adj (f u) (f v) = true)

def partSize (f : Fin 17 → Fin 5) (r : Fin 5) : Nat :=
  countFin (fun v => f v == r)

def homParts (f : Fin 17 → Fin 5) : Nat × Nat × Nat × Nat × Nat :=
  (partSize f ⟨0, by decide⟩, partSize f ⟨1, by decide⟩,
   partSize f ⟨2, by decide⟩, partSize f ⟨3, by decide⟩, partSize f ⟨4, by decide⟩)

/-- Maximum non-edge count `∑ n_i n_{i+1}` in a co-`C_5`-blowup with part sizes `t`. -/
def blowupEdgeT (t : Nat × Nat × Nat × Nat × Nat) : Nat :=
  let (n0, n1, n2, n3, n4) := t
  n0 * n1 + n1 * n2 + n2 * n3 + n3 * n4 + n4 * n0

def setK5 : Fin 17 → Bool := fun v => decide (v.val < 5)
def setC5 : Fin 17 → Bool := fun v => decide (5 ≤ v.val && v.val < 10)
def setC  : Fin 17 → Bool := fun v => decide (v.val < 10)
def setR  : Fin 17 → Bool := fun v => decide (10 ≤ v.val && v.val < 14)
def setI2 : Fin 17 → Bool := fun v => decide (14 ≤ v.val)

def edgeCountBetween (H : FinGraph 17) (A B : Fin 17 → Bool) : Nat :=
  sumFin (fun u => if A u then degIn H B u else 0)

def edgeCountOn (H : FinGraph 17) (A : Fin 17 → Bool) : Nat :=
  sumFin (fun u => if A u then degIn H A u else 0) / 2

/-- Vertices `0..4` form `K_5`, `5..9` form `C_5`, with complete join between them (`e(C) = 40`). -/
def IsK5JoinC5 (H : FinGraph 17) : Prop :=
  (∀ u v : Fin 17, u.val < 5 → v.val < 5 → u ≠ v → H.adj u v = true) ∧
  (∀ u v : Fin 17, 5 ≤ u.val → u.val < 10 → 5 ≤ v.val → v.val < 10 →
    H.adj u v = c5Adj ⟨(u.val - 5) % 5, Nat.mod_lt _ (by decide)⟩ ⟨(v.val - 5) % 5, Nat.mod_lt _ (by decide)⟩) ∧
  (∀ u v : Fin 17, u.val < 5 → 5 ≤ v.val → v.val < 10 → H.adj u v = true)

/-- Explicit external citation predicate for the Gallai (1963) / Kostochka-Yancey (2014)
    minimum edge bound encoded in `GALLAI_TBL_8_14`. -/
def HasGallaiK8LB (r : Nat) : Prop :=
  ∀ C : FinGraph r, VertexCritical C 8 →
    ∃ eC, gallaiMinE 8 r = some eC ∧ eC ≤ edgeCount C

/-- Explicit external citation predicate for a Gallai join decomposition of `M` (`14`v)
    into `(k1, n1)` and `(k2, n2)` critical graphs (`1 ≤ k1 ≤ 4`, `k1 + k2 = 8`). -/
def HasGallaiJoin14 (M : FinGraph 14) : Prop :=
  ∃ (k1 k2 n1 n2 e1 e2 : Nat) (A : Fin 14 → Bool),
    1 ≤ k1 ∧ k1 ≤ 4 ∧ k1 + k2 = 8 ∧
    k1 ≤ n1 ∧ k2 ≤ n2 ∧ n1 + n2 = 14 ∧
    countFin A = n1 ∧
    gallaiMinE k1 n1 = some e1 ∧
    gallaiMinE k2 n2 = some e2 ∧
    e1 + e2 + n1 * n2 ≤ edgeCount M ∧
    (∀ u v : Fin 14, A u = true → A v = false → M.adj u v = true)

/-- Sorted triple `(min, mid, max)` of three natural numbers. -/
def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let x := Nat.min a (Nat.min b c)
  let z := Nat.max a (Nat.max b c)
  let y := a + b + c - x - z
  (x, y, z)

theorem lt17_0  : 0  < 17 := by decide
theorem lt17_1  : 1  < 17 := by decide
theorem lt17_2  : 2  < 17 := by decide
theorem lt17_10 : 10 < 17 := by decide
theorem lt17_11 : 11 < 17 := by decide
theorem lt17_14 : 14 < 17 := by decide
theorem lt17_15 : 15 < 17 := by decide
theorem lt17_16 : 16 < 17 := by decide
theorem lt8_0   : 0  < 8  := by decide
theorem lt8_1   : 1  < 8  := by decide
theorem lt8_2   : 2  < 8  := by decide
theorem lt8_add3 (c5 : Fin 5) : c5.val + 3 < 8 := Nat.add_lt_add_right c5.isLt 3

theorem no_dominated_vertex {n k : Nat} {G : FinGraph n} (hcrit : VertexCritical G k)
    {x y : Fin n} (hxy : x ≠ y) (hdom : ∀ z : Fin n, G.adj x z = true → G.adj y z = true) :
    False := by
  sorry

theorem no_deg_n_minus_2 {n k : Nat} {G : FinGraph n} (hcrit : VertexCritical G k)
    (u : Fin n) (hdeg : deg G u + 2 = n) : False := by
  sorry

theorem branch3_no_universal_in_H {n k : Nat} {G : FinGraph n}
    (hcrit : VertexCritical G k) (hno_univ : ∀ z : Fin n, ¬ IsUniversal G z)
    {v0 v1 v2 u : Fin n} (htrip : IsIndepTriple G v0 v1 v2)
    (hu0 : u ≠ v0) (hu1 : u ≠ v1) (hu2 : u ≠ v2)
    (hunivH : ∀ z : Fin n, z ≠ v0 → z ≠ v1 → z ≠ v2 → z ≠ u → G.adj u z = true) :
    False := by
  sorry

theorem degIn_triple_drop {n : Nat} (G : FinGraph n) (a b c z : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    degIn G (tripleMask a b c) z
      + (if G.adj z a then 1 else 0)
      + (if G.adj z b then 1 else 0)
      + (if G.adj z c then 1 else 0)
    = deg G z := by
  sorry

theorem theorem_F_deg9_nonedge_clique {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {vi vj u v : Fin 20} (hij : vi ≠ vj) (hnadj_ij : G.adj vi vj = false)
    (hdeg_vi : deg G vi = 9)
    (huv : u ≠ v)
    (hvi_u : G.adj vi u = true) (hvi_v : G.adj vi v = true)
    (hvj_u : G.adj vj u = false) (hvj_v : G.adj vj v = false) :
    G.adj u v = true := by
  sorry

theorem corollary_F2_type1 {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {va vb vc u x : Fin 20} (htrip : IsIndepTriple G va vb vc)
    (hux_adj : G.adj u x = true)
    (hdegH : degIn G (tripleMask va vb vc) u = 8)
    (hu_a : G.adj u va = false)
    (hx_b : G.adj vb x = false) (hx_c : G.adj vc x = false)
    (hxb : vb ≠ x) (hxc : vc ≠ x)
    (hub : u ≠ vb) (huc : u ≠ vc) : False := by
  sorry

theorem corollary_F2_type2A {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {va vb vc u x y : Fin 20} (htrip : IsIndepTriple G va vb vc)
    (hux_adj : G.adj u x = true) (huy_adj : G.adj u y = true)
    (hxy_ne : x ≠ y) (hxy_nonadj : G.adj x y = false)
    (hdegH : degIn G (tripleMask va vb vc) u = 8)
    (hu_b : G.adj u vb = false)
    (hx_a : G.adj va x = false) (hy_a : G.adj va y = false)
    (hxa : va ≠ x) (hya : va ≠ y)
    (hua : u ≠ va) : False := by
  sorry

theorem corollary_F3_type2B {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {va vb vc u x y : Fin 20} (htrip : IsIndepTriple G va vb vc)
    (hux_adj : G.adj u x = true) (huy_adj : G.adj u y = true)
    (hxy_ne : x ≠ y) (hxy_nonadj : G.adj x y = false)
    (hdegH : degIn G (tripleMask va vb vc) u = 9)
    (hu_b : G.adj u vb = false) (hu_c : G.adj u vc = false)
    (hx_a : G.adj va x = false) (hy_a : G.adj va y = false)
    (hxa : va ≠ x) (hya : va ≠ y)
    (hua : u ≠ va) : False := by
  sorry

theorem lemma_G1_color_shapes {m s : Nat}
    (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (hpack : 17 ≤ s + 2 * (9 - m))
    (hs_ub : s ≤ (if m = 1 then 0 else if m = 2 then 3 else 6)) :
    (m = 2 ∧ s = 3) ∨ (m = 3 ∧ s = 5) ∨ (m = 3 ∧ s = 6) := by
  sorry

theorem lemma_G1_g_minus_vc_shapes {m s : Nat}
    (hm : m = 1 ∨ m = 2)
    (hpack : 17 ≤ s + 2 * (9 - m))
    (hs_ub : s ≤ (if m = 1 then 1 else 4)) :
    (m = 1 ∧ s = 1) ∨ (m = 2 ∧ s = 3) ∨ (m = 2 ∧ s = 4) := by
  sorry

theorem lemma_G2_part_pos {n0 n1 n2 n3 n4 : Nat}
    (hsum : n0 + n1 + n2 + n3 + n4 = 17)
    (h02 : n0 + n2 ≤ 8) (h13 : n1 + n3 ≤ 8) (h24 : n2 + n4 ≤ 8)
    (h30 : n3 + n0 ≤ 8) (h41 : n4 + n1 ≤ 8) :
    (1 ≤ n0 ∧ n0 ≤ 7) ∧ (1 ≤ n1 ∧ n1 ≤ 7) ∧ (1 ≤ n2 ∧ n2 ≤ 7) ∧
    (1 ≤ n3 ∧ n3 ≤ 7) ∧ (1 ≤ n4 ∧ n4 ≤ 7) := by
  sorry

theorem blowups_26_valid_and_distinct :
    BLOWUPS_26.length = 26 ∧
    BLOWUPS_26.all isValidBlowup = true ∧
    CANON_26.eraseDups.length = 26 := by
  sorry

theorem lemma_G2_exact_26_blowups {n0 n1 n2 n3 n4 : Nat}
    (hsum : n0 + n1 + n2 + n3 + n4 = 17)
    (h02 : n0 + n2 ≤ 8) (h13 : n1 + n3 ≤ 8) (h24 : n2 + n4 ≤ 8)
    (h30 : n3 + n0 ≤ 8) (h41 : n4 + n1 ≤ 8) :
    canon5 (n0, n1, n2, n3, n4) ∈ CANON_26 := by
  sorry

theorem lemma_G2_exhaustive_4_w_regimes {w0 w1 w2 eH : Nat}
    (hw0 : 9 ≤ w0) (h01 : w0 ≤ w1) (h12 : w1 ≤ w2)
    (he_lo : 79 ≤ eH) (he_hi : eH ≤ 81)
    (hbud : eH + w0 + w1 + w2 ≤ 108) :
    (w0 = 9 ∧ w1 = 9 ∧ w2 = 9 ∧ eH ≤ 81) ∨
    (w0 = 9 ∧ w1 = 9 ∧ w2 = 10 ∧ eH ≤ 80) ∨
    (w0 = 9 ∧ w1 = 9 ∧ w2 = 11 ∧ eH ≤ 79) ∨
    (w0 = 9 ∧ w1 = 10 ∧ w2 = 10 ∧ eH ≤ 79) := by
  sorry

theorem edge_range_71_to_81 {eH w0 w1 w2 : Nat}
    (hky : 71 ≤ eH) (hw0 : 9 ≤ w0) (hw1 : 9 ≤ w1) (hw2 : 9 ≤ w2)
    (hbud : eH + w0 + w1 + w2 ≤ 108) :
    (71 ≤ eH ∧ eH ≤ 78) ∨ (79 ≤ eH ∧ eH ≤ 81) := by
  sorry

theorem theorem_G_branch3_bucket1_bridge
    (hPillar1 : ∀ W : B3B1Witness,
      W.isC5Hom = true →
      canon5 W.parts ∈ CANON_26 →
      ((W.w0 = 9 ∧ W.w1 = 9 ∧ W.w2 = 9 ∧ W.eH ≤ 81) ∨
       (W.w0 = 9 ∧ W.w1 = 9 ∧ W.w2 = 10 ∧ W.eH ≤ 80) ∨
       (W.w0 = 9 ∧ W.w1 = 9 ∧ W.w2 = 11 ∧ W.eH ≤ 79) ∨
       (W.w0 = 9 ∧ W.w1 = 10 ∧ W.w2 = 10 ∧ W.eH ≤ 79)) → False)
    (hPillar2 : ∀ W : B3B1Witness, 71 ≤ W.eH → W.eH ≤ 78 → False)
    (hPillar3 : ∀ W : B3B1Witness, W.isC5Hom = false → 79 ≤ W.eH → W.eH ≤ 81 → False) :
    ¬ Nonempty B3B1Witness := by
  sorry

theorem cascading_triple_deg_sum_bound
    {eG eRem e0 dHa dHb dHc dGa dGb dGc : Nat}
    (heG : eG ≤ 108)
    (heRem : e0 ≤ eRem)
    (hsplit : eG = eRem + dGa + dGb + dGc)
    (ha : dHa + 1 ≤ dGa)
    (hb : dHb + 1 ≤ dGb)
    (hc : dHc + 1 ≤ dGc) :
    dHa + dHb + dHc + e0 ≤ 105 := by
  sorry

theorem cascading_triple_pair_forcing {n M : Nat} (H : FinGraph n)
    (hceil : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ M)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnoab : H.adj a b = false)
    (hsum : M < deg H a + deg H b + deg H c) :
    H.adj a c = true ∨ H.adj b c = true := by
  sorry

theorem cascading_M_H_clique {n M : Nat} (H : FinGraph n)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ M)
    {w u v : Fin n} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hnowu : H.adj w u = false) (hnowv : H.adj w v = false)
    (hdegw : M < deg H w + 16) :
    H.adj u v = true := by
  sorry

theorem cascading_e80_deg10_clique (H : FinGraph 17)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 25)
    {w u v : Fin 17} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hnowu : H.adj w u = false) (hnowv : H.adj w v = false)
    (hdegw : 10 ≤ deg H w) :
    H.adj u v = true := by
  sorry

theorem cascading_e79_deg11_clique (H : FinGraph 17)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 26)
    {w u v : Fin 17} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hnowu : H.adj w u = false) (hnowv : H.adj w v = false)
    (hdegw : 11 ≤ deg H w) :
    H.adj u v = true := by
  sorry

theorem cascading_e79_deg10_deg9_no_common_nonnbr (H : FinGraph 17)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 26)
    {a b c : Fin 17} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnoab : H.adj a b = false)
    (hda : 10 ≤ deg H a) (hdb : 9 ≤ deg H b) :
    H.adj a c = true ∨ H.adj b c = true := by
  sorry

theorem cascading_clique_I2_at_least_two {n : Nat} (H : FinGraph n)
    {w w0 w1 w2 : Fin n}
    (hw0 : w ≠ w0) (hw1 : w ≠ w1) (hw2 : w ≠ w2)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hi01 : H.adj w0 w1 = false) (hi02 : H.adj w0 w2 = false) (hi12 : H.adj w1 w2 = false)
    (hclq : ∀ u v, w ≠ u → w ≠ v → u ≠ v →
      H.adj w u = false → H.adj w v = false → H.adj u v = true) :
    (if H.adj w w0 then 1 else 0) +
    (if H.adj w w1 then 1 else 0) +
    (if H.adj w w2 then 1 else 0) ≥ 2 := by
  sorry

theorem bucket2_I2_deg_profiles_e80 {d0 d1 d2 : Nat}
    (h0 : 8 ≤ d0) (h01 : d0 ≤ d1) (h12 : d1 ≤ d2) (hsum : d0 + d1 + d2 ≤ 25) :
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 8) ∨ (d0 = 8 ∧ d1 = 8 ∧ d2 = 9) := by
  sorry

theorem bucket2_I2_deg_profiles_e79 {d0 d1 d2 : Nat}
    (h0 : 8 ≤ d0) (h01 : d0 ≤ d1) (h12 : d1 ≤ d2) (hsum : d0 + d1 + d2 ≤ 26) :
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 8) ∨
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 9) ∨
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 10) ∨
    (d0 = 8 ∧ d1 = 9 ∧ d2 = 9) := by
  sorry

theorem gallai_k8_exact_table :
    gallaiMinE 8 8  = some 28 ∧
    gallaiMinE 8 9  = none    ∧
    gallaiMinE 8 10 = some 40 ∧
    gallaiMinE 8 11 = some 45 ∧
    gallaiMinE 8 12 = some 49 ∧
    gallaiMinE 8 13 = some 52 ∧
    gallaiMinE 8 14 = some 54 := by
  sorry

theorem lemma_H2_gallai_peel_survivors {r eC : Nat}
    (hr_lo : 8 ≤ r) (hr_hi : r ≤ 14)
    (heC : gallaiMinE 8 r = some eC)
    (heM : eC + extraEdgeLB14 r ≤ 56) :
    r = 8 ∨ r = 10 ∨ r = 14 := by
  sorry

theorem lemma_H2_r14_unique_join_has_apex {k1 k2 n1 n2 e1 e2 : Nat}
    (hk1 : 1 ≤ k1) (hk1_le : k1 ≤ 4) (hksum : k1 + k2 = 8)
    (hn1 : k1 ≤ n1) (hn2 : k2 ≤ n2) (hnsum : n1 + n2 = 14)
    (he1 : gallaiMinE k1 n1 = some e1)
    (he2 : gallaiMinE k2 n2 = some e2)
    (hbud : e1 + e2 + n1 * n2 ≤ 56) :
    k1 = 1 ∧ n1 = 1 := by
  sorry

theorem lemma_H3_r14_impossible (H : FinGraph 17)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hmax : ∀ v, deg H v ≤ 14)
    (hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 26)
    (w0 w1 w2 u : Fin 17)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hu0 : u ≠ w0) (hu1 : u ≠ w1) (hu2 : u ≠ w2)
    (hi01 : H.adj w0 w1 = false) (hi02 : H.adj w0 w2 = false) (hi12 : H.adj w1 w2 = false)
    (hapex : ∀ v : Fin 17, v ≠ u → v ≠ w0 → v ≠ w1 → v ≠ w2 → H.adj u v = true) :
    False := by
  sorry

theorem lemma_H3_r10_e80_impossible
    {eC eI2K5 eI2C5 eRC eI2R eR : Nat}
    (heC : eC = 40)
    (hI2K5 : 10 ≤ eI2K5)
    (hI2C5 : 5 ≤ eI2C5)
    (hsumH : eC + eI2K5 + eI2C5 + eRC + eI2R + eR ≤ 80)
    (hdegR : 32 ≤ eRC + eI2R + 2 * eR)
    (heR : eR ≤ 6) :
    False := by
  sorry

theorem lemma_H3_r10_e79_bounds
    {eC k1 eI2K5 eI2C5 eRC eI2R eR : Nat}
    (heC : eC = 40)
    (hk1 : k1 ≤ 5)
    (hI2K5 : 10 - k1 ≤ eI2K5)
    (hI2C5 : 5 ≤ eI2C5)
    (hI2M : 24 ≤ eI2K5 + eI2C5 + eI2R)
    (hI2R : eI2R ≤ 12)
    (hsumH : eC + eI2K5 + eI2C5 + eRC + eI2R + eR ≤ 79)
    (hdegR : 32 ≤ eRC + eI2R + 2 * eR)
    (heR : eR ≤ 6) :
    k1 + eR ≥ 8 ∧ (eR = 5 ∨ eR = 6) ∧ 2 ≤ k1 := by
  sorry

theorem lemma_H3_r10_e79_eR5_exact_forces
    {k1 eI2K5 eI2C5 eRC eI2R d0 d1 d2 : Nat}
    (hk1 : k1 ≤ 5)
    (hI2K5 : 10 - k1 ≤ eI2K5)
    (hI2C5 : 5 ≤ eI2C5)
    (hI2R : eI2R ≤ 12)
    (hsumH : 40 + eI2K5 + eI2C5 + eRC + eI2R + 5 = 79)
    (hI2M : eI2K5 + eI2C5 + eI2R = d0 + d1 + d2)
    (hd0 : 8 ≤ d0) (hd1 : 8 ≤ d1) (hd2 : 8 ≤ d2)
    (hdegR : 32 ≤ eRC + eI2R + 10) :
    eRC = 10 ∧ eI2R = 12 ∧ eI2K5 + eI2C5 = 12 ∧ 3 ≤ k1 ∧
    d0 = 8 ∧ d1 = 8 ∧ d2 = 8 := by
  sorry

theorem lemma_H3_r10_e79_eR5_eight_colorable (H : FinGraph 17)
    (hno_r01 : H.adj ⟨10, lt17_10⟩ ⟨11, lt17_11⟩ = false)
    (hi_01 : H.adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi_02 : H.adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi_12 : H.adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false)
    (colC : Fin 17 → Fin 8)
    (hcolC_prop : ∀ u v : Fin 17, u.val < 10 → v.val < 10 → H.adj u v = true → colC u ≠ colC v)
    (hc0 : ∀ v : Fin 17, v.val < 10 → colC v = ⟨0, lt8_0⟩ → v.val = 0)
    (hc1 : ∀ v : Fin 17, v.val < 10 → colC v = ⟨1, lt8_1⟩ → v.val = 1)
    (hc2 : ∀ v : Fin 17, v.val < 10 → colC v = ⟨2, lt8_2⟩ → v.val = 2)
    (hiso0 : ∀ r : Fin 17, 10 ≤ r.val → r.val < 14 → H.adj ⟨0, lt17_0⟩ r = false)
    (hiso1 : ∀ r : Fin 17, 10 ≤ r.val → r.val < 14 → H.adj ⟨1, lt17_1⟩ r = false)
    (hiso2 : ∀ r : Fin 17, 10 ≤ r.val → r.val < 14 → H.adj ⟨2, lt17_2⟩ r = false)
    (hdegC_I2 : ∀ w : Fin 17, 14 ≤ w.val →
      countFin (fun c5 : Fin 5 =>
        (List.finRange 17).any (fun v => decide (v.val < 10) && H.adj w v &&
          (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) < 5) :
    Colorable H 8 := by
  sorry

theorem min_deg_ge_of_vertex_critical {n k : Nat} {G : FinGraph n}
    (hcrit : VertexCritical G k) (hk : 1 ≤ k) (u : Fin n) :
    k - 1 ≤ deg G u := by
  sorry

theorem graph_induce_deg_eq {emb : Fin 17 → Fin 20} {v0 v1 v2 : Fin 20}
    (G : FinGraph 20) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb) (i : Fin 17) :
    deg (induce G emb) i = degIn G (tripleMask v0 v1 v2) (emb i) := by
  sorry

theorem graph_triple_edge_split {emb : Fin 17 → Fin 20} {v0 v1 v2 : Fin 20}
    (G : FinGraph 20) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb) :
    edgeCount G = edgeCount (induce G emb) + deg G v0 + deg G v1 + deg G v2 := by
  sorry

theorem graph_triple_edge_split17 {emb : Fin 14 → Fin 17} {w0 w1 w2 : Fin 17}
    (H : FinGraph 17) (htrip : IsIndepTriple H w0 w1 w2)
    (hemb : IsTripleComplement17 w0 w1 w2 emb) :
    edgeCount H = edgeCount (induce H emb) + deg H w0 + deg H w1 + deg H w2 := by
  sorry

theorem graph_H_min_deg_8 {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hE1 : SatisfiesCorE1 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb) (i : Fin 17) :
    8 ≤ deg (induce G emb) i := by
  sorry

theorem coC5Hom_parts_sum_17 (f : Fin 17 → Fin 5) :
    let (n0, n1, n2, n3, n4) := homParts f
    n0 + n1 + n2 + n3 + n4 = 17 := by
  sorry

theorem coC5Hom_pair_le_8 {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) (hcf : CliqueFree9 H) (r : Fin 5) :
    partSize f r + partSize f ⟨(r.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ ≤ 8 := by
  sorry

theorem coC5Hom_canon_mem_26 {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) (hcf : CliqueFree9 H) :
    canon5 (homParts f) ∈ CANON_26 := by
  sorry

theorem coC5Hom_edge_ge_min {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) :
    136 ≤ edgeCount H + blowupEdgeT (homParts f) := by
  sorry

theorem bucket1_e79_eliminates_two_blowups {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) (hcf : CliqueFree9 H) (heH : edgeCount H ≤ 79) :
    canon5 (homParts f) ≠ canon5 (1, 4, 4, 4, 4) ∧
    canon5 (homParts f) ≠ canon5 (2, 4, 3, 4, 4) := by
  sorry

theorem bucket1_deg8_forbids_adj_Ubc {G : FinGraph 20} {v0 v1 v2 : Fin 20}
    {emb : Fin 17 → Fin 20}
    (hE1 : SatisfiesCorE1 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    {u x : Fin 17} (hdeg : deg (induce G emb) u = 8)
    (hu0 : G.adj (emb u) v0 = false)
    (hx1 : G.adj v1 (emb x) = false) (hx2 : G.adj v2 (emb x) = false) :
    (induce G emb).adj u x = false := by
  sorry

theorem bucket1_complete_blowup_adj_d8_forbids_Ubc
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    {f : Fin 17 → Fin 5}
    (hind : IndepAtMost3 G) (hE1 : SatisfiesCorE1 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (hbl : IsCompleteCoC5Blowup (induce G emb) f)
    {r : Fin 5} {u1 u2 : Fin 17}
    (hr1 : f u1 = r)
    (hr2 : f u2 = ⟨(r.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)
    (hd1 : deg (induce G emb) u1 = 8)
    (hd2 : deg (induce G emb) u2 = 8)
    (hu1 : G.adj (emb u1) v0 = false)
    (hu2 : G.adj (emb u2) v0 = false) :
    ∀ x : Fin 17, G.adj v1 (emb x) = true ∨ G.adj v2 (emb x) = true := by
  sorry

theorem bucket1_U_inter_sum_ge_5 {G : FinGraph 20} {v0 v1 v2 : Fin 20}
    {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (hsumw : deg G v0 + deg G v1 + deg G v2 ≤ 29) :
    5 ≤ countFin (fun i : Fin 17 => !(G.adj v0 (emb i)) && !(G.adj v1 (emb i)))
      + countFin (fun i : Fin 17 => !(G.adj v0 (emb i)) && !(G.adj v2 (emb i)))
      + countFin (fun i : Fin 17 => !(G.adj v1 (emb i)) && !(G.adj v2 (emb i))) := by
  sorry

theorem bucket1_graph_candidate_reduction
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hcrit : VertexCritical G 10)
    (hind : IndepAtMost3 G)
    (hE1 : SatisfiesCorE1 G)
    (heG : edgeCount G ≤ 108)
    (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (hcf : CliqueFree9 (induce G emb))
    (hky : 71 ≤ edgeCount (induce G emb))
    (hPillar1 : ∀ f : Fin 17 → Fin 5,
      IsCoC5Hom (induce G emb) f →
      canon5 (homParts f) ∈ CANON_26 →
      136 ≤ edgeCount (induce G emb) + blowupEdgeT (homParts f) →
      (let (w0, w1, w2) := sort3 (deg G v0) (deg G v1) (deg G v2)
       let eH := edgeCount (induce G emb)
       (w0 = 9 ∧ w1 = 9 ∧ w2 = 9 ∧ eH ≤ 81) ∨
       (w0 = 9 ∧ w1 = 9 ∧ w2 = 10 ∧ eH ≤ 80) ∨
       (w0 = 9 ∧ w1 = 9 ∧ w2 = 11 ∧ eH ≤ 79 ∧
         canon5 (homParts f) ≠ canon5 (1, 4, 4, 4, 4) ∧
         canon5 (homParts f) ≠ canon5 (2, 4, 3, 4, 4)) ∨
       (w0 = 9 ∧ w1 = 10 ∧ w2 = 10 ∧ eH ≤ 79 ∧
         canon5 (homParts f) ≠ canon5 (1, 4, 4, 4, 4) ∧
         canon5 (homParts f) ≠ canon5 (2, 4, 3, 4, 4))) →
      (5 ≤ countFin (fun i : Fin 17 => !(G.adj v0 (emb i)) && !(G.adj v1 (emb i)))
         + countFin (fun i : Fin 17 => !(G.adj v0 (emb i)) && !(G.adj v2 (emb i)))
         + countFin (fun i : Fin 17 => !(G.adj v1 (emb i)) && !(G.adj v2 (emb i)))) →
      (∀ u x : Fin 17, deg (induce G emb) u = 8 →
        G.adj (emb u) v0 = false → G.adj v1 (emb x) = false → G.adj v2 (emb x) = false →
        (induce G emb).adj u x = false) →
      False)
    (hPillar2 : 71 ≤ edgeCount (induce G emb) → edgeCount (induce G emb) ≤ 78 → False)
    (hPillar3 : (¬ ∃ f : Fin 17 → Fin 5, IsCoC5Hom (induce G emb) f) →
      79 ≤ edgeCount (induce G emb) → edgeCount (induce G emb) ≤ 81 → False) :
    False := by
  sorry

theorem graph_cascading_triple_deg_sum_bound
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20} {e0 : Nat}
    (hind : IndepAtMost3 G)
    (heG : edgeCount G ≤ 108)
    (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (he0 : ∀ a b c : Fin 20, IsIndepTriple G a b c →
      ∀ emb' : Fin 17 → Fin 20, IsTripleComplement a b c emb' →
        e0 ≤ edgeCount (induce G emb'))
    {a b c : Fin 17} (htripH : IsIndepTriple (induce G emb) a b c) :
    deg (induce G emb) a + deg (induce G emb) b + deg (induce G emb) c + e0 ≤ 105 := by
  sorry

theorem extraEdgeLB14_sound {r : Nat} (M : FinGraph 14)
    (hmin : ∀ v : Fin 14, 5 ≤ deg M v)
    (embC : Fin r → Fin 14) (hinj : ∀ i j : Fin r, embC i = embC j → i = j)
    (hr_lo : 8 ≤ r) (hr_hi : r ≤ 14) :
    edgeCount (induce M embC) + extraEdgeLB14 r ≤ edgeCount M := by
  sorry

theorem graph_gallai_peel_survivors {r : Nat}
    {H : FinGraph 17} {w0 w1 w2 : Fin 17} {embM : Fin 14 → Fin 17}
    (hminH : ∀ v : Fin 17, 8 ≤ deg H v)
    (heH : edgeCount H ≤ 80)
    (htrip : IsIndepTriple H w0 w1 w2)
    (hembM : IsTripleComplement17 w0 w1 w2 embM)
    (embC : Fin r → Fin 14) (hinj : ∀ i j : Fin r, embC i = embC j → i = j)
    (hr_lo : 8 ≤ r) (hr_hi : r ≤ 14)
    (hcritC : VertexCritical (induce (induce H embM) embC) 8)
    (hGallai : HasGallaiK8LB r) :
    r = 8 ∨ r = 10 ∨ r = 14 := by
  sorry

theorem bucket2_r14_graph_eliminated
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G)
    (hE1 : SatisfiesCorE1 G)
    (heG : edgeCount G ≤ 108)
    (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (he0 : ∀ a b c : Fin 20, IsIndepTriple G a b c →
      ∀ emb' : Fin 17 → Fin 20, IsTripleComplement a b c emb' →
        79 ≤ edgeCount (induce G emb'))
    (heH : edgeCount (induce G emb) ≤ 80)
    (hmaxH : ∀ v : Fin 17, deg (induce G emb) v ≤ 14)
    {w0 w1 w2 : Fin 17} {embM : Fin 14 → Fin 17}
    (htripH : IsIndepTriple (induce G emb) w0 w1 w2)
    (hembM : IsTripleComplement17 w0 w1 w2 embM)
    (hjoin : HasGallaiJoin14 (induce (induce G emb) embM)) :
    False := by
  sorry

theorem bucket2_r10_e80_graph_eliminated
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G)
    (hE1 : SatisfiesCorE1 G)
    (heG : edgeCount G ≤ 108)
    (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (he0 : ∀ a b c : Fin 20, IsIndepTriple G a b c →
      ∀ emb' : Fin 17 → Fin 20, IsTripleComplement a b c emb' →
        80 ≤ edgeCount (induce G emb'))
    (heH : edgeCount (induce G emb) ≤ 80)
    (hK5C5 : IsK5JoinC5 (induce G emb))
    (hi01 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi02 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi12 : (induce G emb).adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false) :
    False := by
  sorry

theorem bucket2_r10_e79_eR5_graph_eight_colorable
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G)
    (hE1 : SatisfiesCorE1 G)
    (heG : edgeCount G ≤ 108)
    (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (he0 : ∀ a b c : Fin 20, IsIndepTriple G a b c →
      ∀ emb' : Fin 17 → Fin 20, IsTripleComplement a b c emb' →
        79 ≤ edgeCount (induce G emb'))
    (heH : edgeCount (induce G emb) = 79)
    (hK5C5 : IsK5JoinC5 (induce G emb))
    (hi01 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi02 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi12 : (induce G emb).adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false)
    (heR : edgeCountOn (induce G emb) setR = 5) :
    Colorable (induce G emb) 8 := by
  sorry

theorem bucket2_r10_e79_eR6_eI2C12_graph_eight_colorable
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G)
    (hE1 : SatisfiesCorE1 G)
    (heG : edgeCount G ≤ 108)
    (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (he0 : ∀ a b c : Fin 20, IsIndepTriple G a b c →
      ∀ emb' : Fin 17 → Fin 20, IsTripleComplement a b c emb' →
        79 ≤ edgeCount (induce G emb'))
    (heH : edgeCount (induce G emb) = 79)
    (hK5C5 : IsK5JoinC5 (induce G emb))
    (hi01 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi02 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi12 : (induce G emb).adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false)
    (heR : edgeCountOn (induce G emb) setR = 6)
    (heI2C : edgeCountBetween (induce G emb) setI2 setC = 12) :
    Colorable (induce G emb) 8 := by
  sorry

end C27bEarthMoonN20
