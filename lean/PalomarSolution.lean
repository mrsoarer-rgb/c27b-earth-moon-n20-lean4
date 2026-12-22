/-
  PalomarSolution.lean
  Standalone zero-Mathlib Lean 4.35.0 formalization of all 33 pure graph-theory
  structural obstruction theorems for the Earth-Moon biplanar chi >= 10 (n = 20)
  problem (Case I_3-(17, 0) Branch 3 Buckets 1 and 2).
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

/-! ## Section 1: Zero-Mathlib Finite Counting & Simple Graph Infrastructure -/

private theorem countFin_congr : ∀ {n : Nat} {p q : Fin n → Bool},
    (∀ i, p i = q i) → countFin p = countFin q
  | 0, _, _, _ => rfl
  | _ + 1, p, q, h => by
    simp only [countFin, h ⟨0, Nat.zero_lt_succ _⟩]
    rw [countFin_congr (fun i => h i.succ)]

private theorem countFin_split : ∀ {n : Nat} (p q : Fin n → Bool),
    countFin (fun i => p i && q i) + countFin (fun i => !(p i) && q i) = countFin q
  | 0, _, _ => rfl
  | _ + 1, p, q => by
    simp only [countFin]
    have ih := countFin_split (fun i => p i.succ) (fun i => q i.succ)
    have h0 : ∀ a b : Bool,
        (if (a && b) then 1 else 0) + (if (!a && b) then 1 else 0) = if b then 1 else 0 := by
      decide
    have := h0 (p ⟨0, Nat.zero_lt_succ _⟩) (q ⟨0, Nat.zero_lt_succ _⟩)
    omega

private theorem countFin_complement : ∀ {n : Nat} (p : Fin n → Bool),
    countFin p + countFin (fun i => !(p i)) = n
  | 0, _ => rfl
  | n + 1, p => by
    simp only [countFin]
    have ih := countFin_complement (fun i : Fin n => p i.succ)
    have h0 : ∀ b : Bool, (if b then 1 else 0) + (if !b then 1 else 0) = 1 := by decide
    have := h0 (p ⟨0, Nat.zero_lt_succ n⟩)
    omega

private theorem countFin_singleton : ∀ {n : Nat} (w : Fin n),
    countFin (fun i : Fin n => i == w) = 1
  | 0, w => Fin.elim0 w
  | n + 1, ⟨0, _⟩ => by
    simp only [countFin]
    have hzero : countFin (fun i : Fin n => i.succ == (0 : Fin (n + 1))) = 0 := by
      have hfalse : ∀ m : Nat, ∀ q : Fin m → Bool, (∀ j, q j = false) → countFin q = 0 := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro q hq
          simp only [countFin, hq ⟨0, Nat.zero_lt_succ m⟩, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih (fun j => q j.succ) (fun j => hq j.succ)
      apply hfalse
      intro j
      simp [Fin.succ, BEq.beq]
    have h00 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨0, Nat.zero_lt_succ n⟩) = true := by
      simp [BEq.beq]
    simp only [h00, ↓reduceIte]
    have hcongr : countFin (fun i : Fin n => i.succ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) = 0 := hzero
    omega
  | n + 1, ⟨k + 1, hk⟩ => by
    simp only [countFin]
    have hne : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨k + 1, hk⟩) = false := by
      simp [BEq.beq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have ih := countFin_singleton (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n)
    have hcongr : countFin (fun i : Fin n => i.succ == (⟨k + 1, hk⟩ : Fin (n + 1))) =
        countFin (fun i : Fin n => i == (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n)) := by
      apply countFin_congr
      intro i
      cases i with
      | mk iv hiv =>
        simp [BEq.beq, Fin.succ]
    rw [hcongr, ih]

private theorem countFin_erase {n : Nat} (p : Fin n → Bool) (w : Fin n) (hw : p w = true) :
    countFin (fun i => p i && (i != w)) + 1 = countFin p := by
  have hs := countFin_split (fun i => i != w) p
  have h1 : countFin (fun i => (i != w) && p i) = countFin (fun i => p i && (i != w)) :=
    countFin_congr fun i => Bool.and_comm _ _
  have h2 : countFin (fun i => !(i != w) && p i) = countFin (fun i => i == w) := by
    apply countFin_congr
    intro i
    by_cases heq : i = w
    · subst heq; simp [hw]
    · have hne : (i == w) = false := beq_false_of_ne heq
      simp [bne, hne]
  rw [h1, h2, countFin_singleton] at hs
  exact hs

private theorem countFin_erase_false {n : Nat} (p : Fin n → Bool) (w : Fin n) (hw : p w = false) :
    countFin (fun i => p i && (i != w)) = countFin p := by
  apply countFin_congr
  intro i
  by_cases heq : i = w
  · subst heq; simp [hw]
  · simp [bne_iff_ne.mpr heq]

private theorem countFin_ge_1 {n : Nat} {p : Fin n → Bool} (w : Fin n) (hw : p w = true) :
    1 ≤ countFin p := by
  have := countFin_erase p w hw
  omega

private theorem countFin_ge_2 {n : Nat} {p : Fin n → Bool} {u v : Fin n}
    (huv : u ≠ v) (hu : p u = true) (hv : p v = true) :
    2 ≤ countFin p := by
  have h1 := countFin_erase p u hu
  have hv' : (p v && (v != u)) = true := by
    simp [hv, bne_iff_ne.mpr (Ne.symm huv)]
  have h2 := countFin_erase (fun i => p i && (i != u)) v hv'
  omega

private theorem countFin_eq_zero_iff : ∀ {n : Nat} {p : Fin n → Bool},
    countFin p = 0 ↔ ∀ i, p i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    constructor
    · intro h i
      simp only [countFin] at h
      cases i using Fin.cases with
      | zero =>
        cases hp : p ⟨0, Nat.zero_lt_succ n⟩
        · exact hp
        · rw [hp] at h; simp at h
      | succ j =>
        have htail : countFin (fun k : Fin n => p k.succ) = 0 := by
          cases hp : p ⟨0, Nat.zero_lt_succ n⟩ <;> rw [hp] at h <;> simp at h <;> omega
        exact (countFin_eq_zero_iff.mp htail) j
    · intro h
      simp only [countFin, h ⟨0, Nat.zero_lt_succ n⟩, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact countFin_eq_zero_iff.mpr (fun j : Fin n => h j.succ)

private theorem exists_of_countFin_pos {n : Nat} {p : Fin n → Bool} (h : 0 < countFin p) :
    ∃ i : Fin n, p i = true := by
  by_cases hex : ∃ i : Fin n, p i = true
  · exact hex
  · exfalso
    have hall : ∀ i : Fin n, p i = false := by
      intro i
      cases hi : p i
      · rfl
      · exact False.elim (hex ⟨i, hi⟩)
    have hz := countFin_eq_zero_iff.mpr hall
    omega

/-! ## Section 2: Unconditional Structural Lemmas on Vertex-Critical Graphs -/

/-- No-Dominated-Vertex Lemma: in any `k`-vertex-critical graph `G`, no two distinct
    vertices satisfy `N_G(x) ⊆ N_G(y)`. -/
theorem no_dominated_vertex {n k : Nat} {G : FinGraph n} (hcrit : VertexCritical G k)
    {x y : Fin n} (hxy : x ≠ y) (hdom : ∀ z : Fin n, G.adj x z = true → G.adj y z = true) :
    False := by
  have hxy_nonadj : G.adj x y = false := by
    cases h : G.adj x y
    · rfl
    · have := hdom y h; rw [G.loopless] at this; exact absurd this (by decide)
  obtain ⟨c, hc⟩ := hcrit.2 x
  apply hcrit.1
  refine ⟨fun z => if z = x then c y else c z, ?_⟩
  intro u v huv
  by_cases hu : u = x <;> by_cases hv : v = x
  · subst hu; subst hv; rw [G.loopless] at huv; exact absurd huv (by decide)
  · subst hu
    simp only [↓reduceIte, hv]
    have hyv : G.adj y v = true := hdom v huv
    exact hc y v (bne_iff_ne.mpr (Ne.symm hxy)) (bne_iff_ne.mpr hv) hyv
  · subst hv
    simp only [hu, ↓reduceIte]
    have hxu : G.adj v u = true := by rw [G.symm]; exact huv
    have hyu : G.adj y u = true := hdom u hxu
    have huy : G.adj u y = true := by rw [G.symm]; exact hyu
    exact hc u y (bne_iff_ne.mpr hu) (bne_iff_ne.mpr (Ne.symm hxy)) huy
  · simp only [hu, hv, ↓reduceIte]
    exact hc u v (bne_iff_ne.mpr hu) (bne_iff_ne.mpr hv) huv

/-- No-Deg-(n-2) Lemma: in any `k`-vertex-critical graph `G` on `n` vertices,
    no vertex has degree `n - 2`. -/
theorem no_deg_n_minus_2 {n k : Nat} {G : FinGraph n} (hcrit : VertexCritical G k)
    (u : Fin n) (hdeg : deg G u + 2 = n) : False := by
  have hcomp := countFin_complement (fun v => G.adj u v)
  have hnonadj_cnt : countFin (fun v => !(G.adj u v)) = 2 := by
    unfold deg at hdeg; omega
  have hu_self : !(G.adj u u) = true := by simp [G.loopless]
  have h_other_cnt : countFin (fun v => !(G.adj u v) && (v != u)) = 1 := by
    have := countFin_erase (fun v => !(G.adj u v)) u hu_self
    omega
  obtain ⟨w, hw⟩ := exists_of_countFin_pos (by omega : 0 < countFin (fun v => !(G.adj u v) && (v != u)))
  have hwu : w ≠ u := by
    have : (w != u) = true := (Bool.and_eq_true _ _).mp hw |>.2
    exact bne_iff_ne.mp this
  have huw_false : G.adj u w = false := by
    have : !(G.adj u w) = true := (Bool.and_eq_true _ _).mp hw |>.1
    cases h : G.adj u w <;> simp_all
  have h_all_other_adj : ∀ z : Fin n, z ≠ u → z ≠ w → G.adj u z = true := by
    intro z hzu hzw
    cases h : G.adj u z
    · exfalso
      have hz_p : (!(G.adj u z) && (z != u)) = true := by
        simp [h, bne_iff_ne.mpr hzu]
      have h2 := countFin_ge_2 (p := fun v => !(G.adj u v) && (v != u)) hzw hz_p hw
      omega
    · rfl
  -- Now color G - w with (k - 1) colors and give w the color of u!
  obtain ⟨c, hc⟩ := hcrit.2 w
  apply hcrit.1
  refine ⟨fun z => if z = w then c u else c z, ?_⟩
  intro a b hab
  by_cases ha : a = w <;> by_cases hb : b = w
  · subst ha; subst hb; rw [G.loopless] at hab; exact absurd hab (by decide)
  · subst ha
    simp only [↓reduceIte, hb]
    have hbu : b ≠ u := by
      intro hEq; subst hEq; rw [G.symm, huw_false] at hab; exact absurd hab (by decide)
    have hub : G.adj u b = true := h_all_other_adj b hbu hb
    exact hc u b (bne_iff_ne.mpr (Ne.symm hwu)) (bne_iff_ne.mpr hb) hub
  · subst hb
    simp only [ha, ↓reduceIte]
    have hau : a ≠ u := by
      intro hEq; subst hEq; rw [huw_false] at hab; exact absurd hab (by decide)
    have hua : G.adj u a = true := h_all_other_adj a hau ha
    have hau_adj : G.adj a u = true := by rw [G.symm]; exact hua
    exact hc a u (bne_iff_ne.mpr ha) (bne_iff_ne.mpr (Ne.symm hwu)) hau_adj
  · simp only [ha, hb, ↓reduceIte]
    exact hc a b (bne_iff_ne.mpr ha) (bne_iff_ne.mpr hb) hab

/-- Branch 3 (`t_univ(G) = 0`) forbids any vertex `u ∈ V(H)` from being universal in `H = G - I_3`. -/
theorem branch3_no_universal_in_H {n k : Nat} {G : FinGraph n}
    (hcrit : VertexCritical G k) (hno_univ : ∀ z : Fin n, ¬ IsUniversal G z)
    {v0 v1 v2 u : Fin n} (htrip : IsIndepTriple G v0 v1 v2)
    (hu0 : u ≠ v0) (hu1 : u ≠ v1) (hu2 : u ≠ v2)
    (hunivH : ∀ z : Fin n, z ≠ v0 → z ≠ v1 → z ≠ v2 → z ≠ u → G.adj u z = true) :
    False := by
  apply hno_univ u
  intro z hzu
  by_cases hz0 : z = v0
  · rw [hz0]
    cases h : G.adj u v0
    · exfalso
      apply no_dominated_vertex hcrit (Ne.symm hu0)
      intro w hvw
      have hw0 : w ≠ v0 := by intro hEq; subst hEq; rw [G.loopless] at hvw; exact absurd hvw (by decide)
      have hw1 : w ≠ v1 := by intro hEq; subst hEq; rw [htrip.2.2.2.1] at hvw; exact absurd hvw (by decide)
      have hw2 : w ≠ v2 := by intro hEq; subst hEq; rw [htrip.2.2.2.2.2] at hvw; exact absurd hvw (by decide)
      have hwu : w ≠ u := by intro hEq; subst hEq; rw [G.symm, h] at hvw; exact absurd hvw (by decide)
      exact hunivH w hw0 hw1 hw2 hwu
    · rfl
  · by_cases hz1 : z = v1
    · rw [hz1]
      cases h : G.adj u v1
      · exfalso
        apply no_dominated_vertex hcrit (Ne.symm hu1)
        intro w hvw
        have hw0 : w ≠ v0 := by intro hEq; subst hEq; rw [G.symm, htrip.2.2.2.1] at hvw; exact absurd hvw (by decide)
        have hw1 : w ≠ v1 := by intro hEq; subst hEq; rw [G.loopless] at hvw; exact absurd hvw (by decide)
        have hw2 : w ≠ v2 := by intro hEq; subst hEq; rw [htrip.2.2.2.2.1] at hvw; exact absurd hvw (by decide)
        have hwu : w ≠ u := by intro hEq; subst hEq; rw [G.symm, h] at hvw; exact absurd hvw (by decide)
        exact hunivH w hw0 hw1 hw2 hwu
      · rfl
    · by_cases hz2 : z = v2
      · rw [hz2]
        cases h : G.adj u v2
        · exfalso
          apply no_dominated_vertex hcrit (Ne.symm hu2)
          intro w hvw
          have hw0 : w ≠ v0 := by intro hEq; subst hEq; rw [G.symm, htrip.2.2.2.2.2] at hvw; exact absurd hvw (by decide)
          have hw1 : w ≠ v1 := by intro hEq; subst hEq; rw [G.symm, htrip.2.2.2.2.1] at hvw; exact absurd hvw (by decide)
          have hw2 : w ≠ v2 := by intro hEq; subst hEq; rw [G.loopless] at hvw; exact absurd hvw (by decide)
          have hwu : w ≠ u := by intro hEq; subst hEq; rw [G.symm, h] at hvw; exact absurd hvw (by decide)
          exact hunivH w hw0 hw1 hw2 hwu
        · rfl
      · exact hunivH z hz0 hz1 hz2 hzu

/-! ## Section 3: Theorem F and Corollaries F.1–F.3 (Corollary E1 Degree-Drop Barriers) -/

theorem degIn_triple_drop {n : Nat} (G : FinGraph n) (a b c z : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    degIn G (tripleMask a b c) z
      + (if G.adj z a then 1 else 0)
      + (if G.adj z b then 1 else 0)
      + (if G.adj z c then 1 else 0)
    = deg G z := by
  unfold degIn deg tripleMask
  have hstep1 :
      countFin (fun x => (x != a && x != b && x != c) && G.adj z x)
        + (if G.adj z c then 1 else 0)
      = countFin (fun x => (x != a && x != b) && G.adj z x) := by
    have hre : countFin (fun x => (x != a && x != b && x != c) && G.adj z x)
        = countFin (fun x => ((x != a && x != b) && G.adj z x) && (x != c)) := by
      apply countFin_congr; intro x
      cases (x != a) <;> cases (x != b) <;> cases (x != c) <;> cases (G.adj z x) <;> rfl
    rw [hre]
    cases hzc : G.adj z c
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact countFin_erase_false (fun x => (x != a && x != b) && G.adj z x) c (by simp [hzc])
    · simp only [↓reduceIte]
      have hp : ((c != a && c != b) && G.adj z c) = true := by
        simp [hzc, bne_iff_ne.mpr (Ne.symm hac), bne_iff_ne.mpr (Ne.symm hbc)]
      exact countFin_erase (fun x => (x != a && x != b) && G.adj z x) c hp
  have hstep2 :
      countFin (fun x => (x != a && x != b) && G.adj z x)
        + (if G.adj z b then 1 else 0)
      = countFin (fun x => (x != a) && G.adj z x) := by
    have hre : countFin (fun x => (x != a && x != b) && G.adj z x)
        = countFin (fun x => ((x != a) && G.adj z x) && (x != b)) := by
      apply countFin_congr; intro x
      cases (x != a) <;> cases (x != b) <;> cases (G.adj z x) <;> rfl
    rw [hre]
    cases hzb : G.adj z b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact countFin_erase_false (fun x => (x != a) && G.adj z x) b (by simp [hzb])
    · simp only [↓reduceIte]
      have hp : ((b != a) && G.adj z b) = true := by
        simp [hzb, bne_iff_ne.mpr (Ne.symm hab)]
      exact countFin_erase (fun x => (x != a) && G.adj z x) b hp
  have hstep3 :
      countFin (fun x => (x != a) && G.adj z x)
        + (if G.adj z a then 1 else 0)
      = countFin (fun x => G.adj z x) := by
    have hre : countFin (fun x => (x != a) && G.adj z x)
        = countFin (fun x => G.adj z x && (x != a)) := by
      apply countFin_congr; intro x; exact Bool.and_comm _ _
    rw [hre]
    cases hza : G.adj z a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact countFin_erase_false (fun x => G.adj z x) a hza
    · simp only [↓reduceIte]
      exact countFin_erase (fun x => G.adj z x) a hza
  omega

/-- **Theorem F (Degree-9 Non-Edge Clique Law):**
    Under Corollary E1, if `deg_G(v_i) = 9`, then for any `v_j ∈ I_3 \ {v_i}`,
    `W_i ∩ U_j` is a clique in `H` (no two vertices of `W_i ∩ U_j` are non-adjacent). -/
theorem theorem_F_deg9_nonedge_clique {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {vi vj u v : Fin 20} (hij : vi ≠ vj) (hnadj_ij : G.adj vi vj = false)
    (hdeg_vi : deg G vi = 9)
    (huv : u ≠ v)
    (hvi_u : G.adj vi u = true) (hvi_v : G.adj vi v = true)
    (hvj_u : G.adj vj u = false) (hvj_v : G.adj vj v = false) :
    G.adj u v = true := by
  cases h : G.adj u v
  · exfalso
    have hju : vj ≠ u := by
      intro hEq; subst hEq; rw [hnadj_ij] at hvi_u; exact absurd hvi_u (by decide)
    have hjv : vj ≠ v := by
      intro hEq; subst hEq; rw [hnadj_ij] at hvi_v; exact absurd hvi_v (by decide)
    have hiu : vi ≠ u := by
      intro hEq; subst hEq; rw [G.loopless] at hvi_u; exact absurd hvi_u (by decide)
    have hiv : vi ≠ v := by
      intro hEq; subst hEq; rw [G.loopless] at hvi_v; exact absurd hvi_v (by decide)
    have htrip' : IsIndepTriple G vj u v := ⟨hju, huv, hjv, hvj_u, h, hvj_v⟩
    have hlb := hE1 vj u v htrip' vi hij hiu hiv
    have hdrop := degIn_triple_drop G vj u v vi hju huv hjv
    rw [hnadj_ij, hvi_u, hvi_v, hdeg_vi] at hdrop
    simp at hdrop
    omega
  · rfl

/-- **Corollary F.2(1) (Type 1 Clause at `deg_H(u) = 8`):**
    If `deg_H(u) = 8` and `u x ∈ E(H)`, then `u ∈ U_a` and `x ∈ U_b ∩ U_c` is impossible. -/
theorem corollary_F2_type1 {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {va vb vc u x : Fin 20} (htrip : IsIndepTriple G va vb vc)
    (hux_adj : G.adj u x = true)
    (hdegH : degIn G (tripleMask va vb vc) u = 8)
    (hu_a : G.adj u va = false)
    (hx_b : G.adj vb x = false) (hx_c : G.adj vc x = false)
    (hxb : vb ≠ x) (hxc : vc ≠ x)
    (hub : u ≠ vb) (huc : u ≠ vc) : False := by
  have hux_ne : u ≠ x := by
    intro hEq; subst hEq; rw [G.loopless] at hux_adj; exact absurd hux_adj (by decide)
  have htrip' : IsIndepTriple G vb vc x :=
    ⟨htrip.2.1, hxc, hxb, htrip.2.2.2.2.1, hx_c, hx_b⟩
  have hlb := hE1 vb vc x htrip' u hub huc hux_ne
  have hdrop1 := degIn_triple_drop G va vb vc u htrip.1 htrip.2.1 htrip.2.2.1
  have hdrop2 := degIn_triple_drop G vb vc x u htrip.2.1 hxc hxb
  rw [hdegH, hu_a] at hdrop1
  rw [hux_adj] at hdrop2
  -- Notice both `hdrop1` and `hdrop2` share `(if G.adj u vb) + (if G.adj u vc)`!
  simp at hdrop1 hdrop2
  omega

/-- **Corollary F.2(2) (Type 2A Clause at `deg_H(u) = 8`):**
    If `deg_H(u) = 8`, `x y ∈ E(T)` (non-edge in `H`) with `u x, u y ∈ E(H)`,
    then `u ∈ U_b` and `x, y ∈ U_a` (`a ≠ b`) is impossible. -/
theorem corollary_F2_type2A {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {va vb vc u x y : Fin 20} (htrip : IsIndepTriple G va vb vc)
    (hux_adj : G.adj u x = true) (huy_adj : G.adj u y = true)
    (hxy_ne : x ≠ y) (hxy_nonadj : G.adj x y = false)
    (hdegH : degIn G (tripleMask va vb vc) u = 8)
    (hu_b : G.adj u vb = false)
    (hx_a : G.adj va x = false) (hy_a : G.adj va y = false)
    (hxa : va ≠ x) (hya : va ≠ y)
    (hua : u ≠ va) : False := by
  have hux_ne : u ≠ x := by
    intro hEq; subst hEq; rw [G.loopless] at hux_adj; exact absurd hux_adj (by decide)
  have huy_ne : u ≠ y := by
    intro hEq; subst hEq; rw [G.loopless] at huy_adj; exact absurd huy_adj (by decide)
  have htrip' : IsIndepTriple G va x y := ⟨hxa, hxy_ne, hya, hx_a, hxy_nonadj, hy_a⟩
  have hlb := hE1 va x y htrip' u hua hux_ne huy_ne
  have hdrop1 := degIn_triple_drop G va vb vc u htrip.1 htrip.2.1 htrip.2.2.1
  have hdrop2 := degIn_triple_drop G va x y u hxa hxy_ne hya
  rw [hdegH, hu_b] at hdrop1
  rw [hux_adj, huy_adj] at hdrop2
  simp at hdrop1 hdrop2
  have hc_le : (if G.adj u vc = true then 1 else 0) ≤ 1 := by
    cases G.adj u vc <;> decide
  omega

/-- **Corollary F.3 (Type 2B Clause at `deg_H(u) = 9`):**
    If `deg_H(u) = 9`, `x y ∈ E(T)` with `u x, u y ∈ E(H)`,
    then `u ∈ U_b ∩ U_c` and `x, y ∈ U_a` is impossible. -/
theorem corollary_F3_type2B {G : FinGraph 20} (hE1 : SatisfiesCorE1 G)
    {va vb vc u x y : Fin 20} (htrip : IsIndepTriple G va vb vc)
    (hux_adj : G.adj u x = true) (huy_adj : G.adj u y = true)
    (hxy_ne : x ≠ y) (hxy_nonadj : G.adj x y = false)
    (hdegH : degIn G (tripleMask va vb vc) u = 9)
    (hu_b : G.adj u vb = false) (hu_c : G.adj u vc = false)
    (hx_a : G.adj va x = false) (hy_a : G.adj va y = false)
    (hxa : va ≠ x) (hya : va ≠ y)
    (hua : u ≠ va) : False := by
  have hux_ne : u ≠ x := by
    intro hEq; subst hEq; rw [G.loopless] at hux_adj; exact absurd hux_adj (by decide)
  have huy_ne : u ≠ y := by
    intro hEq; subst hEq; rw [G.loopless] at huy_adj; exact absurd huy_adj (by decide)
  have htrip' : IsIndepTriple G va x y := ⟨hxa, hxy_ne, hya, hx_a, hxy_nonadj, hy_a⟩
  have hlb := hE1 va x y htrip' u hua hux_ne huy_ne
  have hdrop1 := degIn_triple_drop G va vb vc u htrip.1 htrip.2.1 htrip.2.2.1
  have hdrop2 := degIn_triple_drop G va x y u hxa hxy_ne hya
  rw [hdegH, hu_b, hu_c] at hdrop1
  rw [hux_adj, huy_adj] at hdrop2
  simp at hdrop1 hdrop2
  omega

/-! ## Section 4: Lemma G.1 — Exhaustive 9-Colorability Shape Bounds -/

/-- Exact arithmetic exhaustiveness of Shapes `S1-2` (`m=2, s=3`), `S1-1` (`m=3, s=5`),
    and `S2` (`m=3, s=6`) for any 9-coloring of `G = H + I_3` with `α(H) = 2, α(G) = 3`. -/
theorem lemma_G1_color_shapes {m s : Nat}
    (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (hpack : 17 ≤ s + 2 * (9 - m))
    (hs_ub : s ≤ (if m = 1 then 0 else if m = 2 then 3 else 6)) :
    (m = 2 ∧ s = 3) ∨ (m = 3 ∧ s = 5) ∨ (m = 3 ∧ s = 6) := by
  rcases hm with rfl | rfl | rfl <;> simp at hpack hs_ub <;> omega

/-- Exact arithmetic exhaustiveness of `G - v_c` 9-colorability shapes:
    `(m=1, s=1)` [shared `U_a ∩ U_b`], `(m=2, s=3)` [edge + singleton], `(m=2, s=4)` [2 disjoint edges]. -/
theorem lemma_G1_g_minus_vc_shapes {m s : Nat}
    (hm : m = 1 ∨ m = 2)
    (hpack : 17 ≤ s + 2 * (9 - m))
    (hs_ub : s ≤ (if m = 1 then 1 else 4)) :
    (m = 1 ∧ s = 1) ∨ (m = 2 ∧ s = 3) ∨ (m = 2 ∧ s = 4) := by
  rcases hm with rfl | rfl <;> simp at hpack hs_ub <;> omega

/-! ## Section 5: Lemma G.2 — Exact 26-Blowup Classification & 4 Exhaustive `w`-Regimes -/

/-- Algebraic 1-line lower bound: any `C_5`-blowup on 17 vertices with `n_r + n_{r+2} <= 8`
    automatically satisfies `1 <= n_r <= 7` for every part `r`. -/
theorem lemma_G2_part_pos {n0 n1 n2 n3 n4 : Nat}
    (hsum : n0 + n1 + n2 + n3 + n4 = 17)
    (h02 : n0 + n2 ≤ 8) (h13 : n1 + n3 ≤ 8) (h24 : n2 + n4 ≤ 8)
    (h30 : n3 + n0 ≤ 8) (h41 : n4 + n1 ≤ 8) :
    (1 ≤ n0 ∧ n0 ≤ 7) ∧ (1 ≤ n1 ∧ n1 ≤ 7) ∧ (1 ≤ n2 ∧ n2 ≤ 7) ∧
    (1 ≤ n3 ∧ n3 ≤ 7) ∧ (1 ≤ n4 ∧ n4 ≤ 7) := by
  omega

theorem blowups_26_valid_and_distinct :
    BLOWUPS_26.length = 26 ∧
    BLOWUPS_26.all isValidBlowup = true ∧
    CANON_26.eraseDups.length = 26 := by
  decide

private def checkAllValidIn26 : Bool :=
  (List.range 8).all fun n0 =>
  (List.range 8).all fun n1 =>
  (List.range 8).all fun n2 =>
  (List.range 8).all fun n3 =>
    let s4 := n0 + n1 + n2 + n3
    if s4 > 17 then true else
    let n4 := 17 - s4
    !(isValidBlowup (n0, n1, n2, n3, n4)) || CANON_26.contains (canon5 (n0, n1, n2, n3, n4))

private theorem checkAllValidIn26_true : checkAllValidIn26 = true := by decide

private theorem list_all_range {k : Nat} {f : Nat → Bool}
    (h : (List.range k).all f = true) {x : Nat} (hx : x < k) : f x = true :=
  (List.all_eq_true.mp h) x (List.mem_range.mpr hx)

/-- **Lemma G.2 (Kernel-Checked Exact `26`-Blowup Completeness):**
    Every 5-tuple `(n0, n1, n2, n3, n4) : Nat^5` summing to `17` with all five
    non-adjacent sums `n_r + n_{r+2} <= 8` is dihedrally equivalent to one of the
    exact `26` blowups in `BLOWUPS_26`. -/
theorem lemma_G2_exact_26_blowups {n0 n1 n2 n3 n4 : Nat}
    (hsum : n0 + n1 + n2 + n3 + n4 = 17)
    (h02 : n0 + n2 ≤ 8) (h13 : n1 + n3 ≤ 8) (h24 : n2 + n4 ≤ 8)
    (h30 : n3 + n0 ≤ 8) (h41 : n4 + n1 ≤ 8) :
    canon5 (n0, n1, n2, n3, n4) ∈ CANON_26 := by
  have hb := lemma_G2_part_pos hsum h02 h13 h24 h30 h41
  have h0 := list_all_range checkAllValidIn26_true (by omega : n0 < 8)
  have h1 := list_all_range h0 (by omega : n1 < 8)
  have h2 := list_all_range h1 (by omega : n2 < 8)
  have h3 := list_all_range h2 (by omega : n3 < 8)
  have hle : ¬ (n0 + n1 + n2 + n3 > 17) := by omega
  have hn4 : 17 - (n0 + n1 + n2 + n3) = n4 := by omega
  dsimp only at h3
  have hite : (if n0 + n1 + n2 + n3 > 17 then true
      else !(isValidBlowup (n0, n1, n2, n3, 17 - (n0 + n1 + n2 + n3))) ||
        CANON_26.contains (canon5 (n0, n1, n2, n3, 17 - (n0 + n1 + n2 + n3)))) =
      (!(isValidBlowup (n0, n1, n2, n3, 17 - (n0 + n1 + n2 + n3))) ||
        CANON_26.contains (canon5 (n0, n1, n2, n3, 17 - (n0 + n1 + n2 + n3)))) :=
    ite_eq_right (fun h => absurd h hle)
  rw [hite, hn4] at h3
  have hv : isValidBlowup (n0, n1, n2, n3, n4) = true := by
    unfold isValidBlowup
    simp [hsum, h02, h13, h24, h30, h41]
  rw [hv] at h3
  simp only [Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.mp h3

/-- **Lemma G.2 (Exhaustive 4 Degree Regimes for `e(H) ∈ {79, 80, 81}`):**
    Any sorted triple `9 <= w0 <= w1 <= w2` with `79 <= eH <= 81` and
    `eH + w0 + w1 + w2 <= 108` lies in one of the exact 4 Pillar 1 regimes. -/
theorem lemma_G2_exhaustive_4_w_regimes {w0 w1 w2 eH : Nat}
    (hw0 : 9 ≤ w0) (h01 : w0 ≤ w1) (h12 : w1 ≤ w2)
    (he_lo : 79 ≤ eH) (he_hi : eH ≤ 81)
    (hbud : eH + w0 + w1 + w2 ≤ 108) :
    (w0 = 9 ∧ w1 = 9 ∧ w2 = 9 ∧ eH ≤ 81) ∨
    (w0 = 9 ∧ w1 = 9 ∧ w2 = 10 ∧ eH ≤ 80) ∨
    (w0 = 9 ∧ w1 = 9 ∧ w2 = 11 ∧ eH ≤ 79) ∨
    (w0 = 9 ∧ w1 = 10 ∧ w2 = 10 ∧ eH ≤ 79) := by
  omega

/-- Exact edge-range partition across all 11 layers `e(H) ∈ {71..81}` (`L_KY(9, 17) = 71`). -/
theorem edge_range_71_to_81 {eH w0 w1 w2 : Nat}
    (hky : 71 ≤ eH) (hw0 : 9 ≤ w0) (hw1 : 9 ≤ w1) (hw2 : 9 ≤ w2)
    (hbud : eH + w0 + w1 + w2 ≤ 108) :
    (71 ≤ eH ∧ eH ≤ 78) ∨ (79 ≤ eH ∧ eH ≤ 81) := by
  omega

/-! ## Section 6: Theorem G Master Reduction Bridge (Combining Pillars 1, 2, 3) -/

/-- **Theorem G (Complete Branch 3 Bucket 1 Reduction Bridge):**
    Given the three certified pillar non-existence theorems:
      - `hPillar1`: no `C_5`-homomorphic witness in any of the 26 blowups × 4 regimes,
      - `hPillar2`: no witness at `e(H) ∈ {71..78}`,
      - `hPillar3`: no non-`C_5`-homomorphic witness at `e(H) ∈ {79, 80, 81}`,
    no Branch 3 Bucket 1 witness exists. -/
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
  rintro ⟨W⟩
  have hrange := edge_range_71_to_81 W.h_ky W.h_w0 (Nat.le_trans W.h_w0 W.h_w01)
    (Nat.le_trans W.h_w0 (Nat.le_trans W.h_w01 W.h_w12)) W.h_bud
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact hPillar2 W hlo hhi
  · cases hc5 : W.isC5Hom
    · exact hPillar3 W hc5 hlo hhi
    · have hreg := lemma_G2_exhaustive_4_w_regimes W.h_w0 W.h_w01 W.h_w12 hlo hhi W.h_bud
      have hbl := W.h_c5_blowup hc5
      rcases W with ⟨eH, w0, w1, w2, isC5Hom, ⟨n0, n1, n2, n3, n4⟩, _, _, _, _, _, _⟩
      dsimp at hbl
      have h26 := lemma_G2_exact_26_blowups hbl.1 hbl.2.1 hbl.2.2.1 hbl.2.2.2.1 hbl.2.2.2.2.1 hbl.2.2.2.2.2
      exact hPillar1 ⟨eH, w0, w1, w2, isC5Hom, (n0, n1, n2, n3, n4), ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ hc5 h26 hreg

private theorem countFin_le_of_imp : ∀ {n : Nat} (p q : Fin n → Bool),
    (∀ i, p i = true → q i = true) → countFin p ≤ countFin q
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, p, q, h => by
    simp only [countFin]
    have ih := countFin_le_of_imp (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ)
    have h0 : (if p ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) ≤
              (if q ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) := by
      cases hp : p ⟨0, Nat.zero_lt_succ _⟩
      · simp
      · rw [h _ hp]; simp
    omega

private theorem countFin_all_true : ∀ (n : Nat), countFin (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by
    simp only [countFin, ↓reduceIte, countFin_all_true n]
    omega

private theorem exists_false_of_countFin_lt : ∀ {n : Nat} (p : Fin n → Bool),
    countFin p < n → ∃ i : Fin n, p i = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, h => by
    simp only [countFin] at h
    cases hp0 : p ⟨0, Nat.zero_lt_succ n⟩
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, hp0⟩
    · rw [hp0] at h
      simp only [↓reduceIte] at h
      have ⟨j, hj⟩ := exists_false_of_countFin_lt (fun i : Fin n => p i.succ) (by omega)
      exact ⟨j.succ, hj⟩

/-! ## Section 2: Theorem H.1 — Cascading Triple Degree-Sum Ceiling & `M_H(w)`-Clique -/

/-- **Theorem H.1a (Cascading Independent-Triple Degree-Sum Ceiling):**
    In a 20-vertex graph `G` with `e(G) ≤ 108` and `α(G) = 3`, let `H = G - I_1`.
    Since every `v ∈ V(H)` has a neighbor in `I_1`, `deg_G(v) ≥ deg_H(v) + 1`.
    If every independent triple `I' ⊂ V(G)` satisfies `e(G - I') ≥ e_0`, then every
    independent triple `{a, b, c} ⊂ V(H)` satisfies `deg_H(a) + deg_H(b) + deg_H(c) ≤ 105 - e_0`. -/
theorem cascading_triple_deg_sum_bound
    {eG eRem e0 dHa dHb dHc dGa dGb dGc : Nat}
    (heG : eG ≤ 108)
    (heRem : e0 ≤ eRem)
    (hsplit : eG = eRem + dGa + dGb + dGc)
    (ha : dHa + 1 ≤ dGa)
    (hb : dHb + 1 ≤ dGb)
    (hc : dHc + 1 ≤ dGc) :
    dHa + dHb + dHc + e0 ≤ 105 := by
  omega

/-- **Theorem H.1b (Pairwise Non-Edge Forcing):**
    If every independent triple `{a, b, c}` in `H` has degree sum `≤ M`, then any
    non-adjacent pair `(a, b)` and third vertex `c` with `deg_H(a) + deg_H(b) + deg_H(c) > M`
    must have `c` adjacent to `a` or `b`. -/
theorem cascading_triple_pair_forcing {n M : Nat} (H : FinGraph n)
    (hceil : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ M)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnoab : H.adj a b = false)
    (hsum : M < deg H a + deg H b + deg H c) :
    H.adj a c = true ∨ H.adj b c = true := by
  cases h1 : H.adj a c
  · cases h2 : H.adj b c
    · exfalso
      have hle := hceil a b c hab hac hbc hnoab h1 h2
      omega
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Theorem H.1c (Cascading `M_H(w)`-Clique Lemma):**
    If `δ(H) ≥ 8` and every independent triple has degree sum `≤ M`, then for every
    `w` with `deg_H(w) + 16 > M` (i.e., `deg_H(w) ≥ 10` at `M = 25` [`e=80`], or
    `deg_H(w) ≥ 11` at `M = 26` [`e=79`]), the non-neighborhood `M_H(w)` is a clique. -/
theorem cascading_M_H_clique {n M : Nat} (H : FinGraph n)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ M)
    {w u v : Fin n} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hnowu : H.adj w u = false) (hnowv : H.adj w v = false)
    (hdegw : M < deg H w + 16) :
    H.adj u v = true := by
  cases h : H.adj u v
  · exfalso
    have hle := hceil w u v hwu hwv huv hnowu hnowv h
    have hdu := hmin u
    have hdv := hmin v
    omega
  · rfl

theorem cascading_e80_deg10_clique (H : FinGraph 17)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 25)
    {w u v : Fin 17} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hnowu : H.adj w u = false) (hnowv : H.adj w v = false)
    (hdegw : 10 ≤ deg H w) :
    H.adj u v = true :=
  cascading_M_H_clique H hmin hceil hwu hwv huv hnowu hnowv (by omega)

theorem cascading_e79_deg11_clique (H : FinGraph 17)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 26)
    {w u v : Fin 17} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v)
    (hnowu : H.adj w u = false) (hnowv : H.adj w v = false)
    (hdegw : 11 ≤ deg H w) :
    H.adj u v = true :=
  cascading_M_H_clique H hmin hceil hwu hwv huv hnowu hnowv (by omega)

/-- **Corollary (e = 79 Pairwise `(10, 9)` Non-Edge Forcing):**
    At `M = 26` (`e = 79`) and `δ(H) ≥ 8`, any non-adjacent pair `(a, b)` with
    `deg_H(a) ≥ 10` and `deg_H(b) ≥ 9` has no common non-neighbor. -/
theorem cascading_e79_deg10_deg9_no_common_nonnbr (H : FinGraph 17)
    (hmin : ∀ v, 8 ≤ deg H v)
    (hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 26)
    {a b c : Fin 17} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnoab : H.adj a b = false)
    (hda : 10 ≤ deg H a) (hdb : 9 ≤ deg H b) :
    H.adj a c = true ∨ H.adj b c = true :=
  cascading_triple_pair_forcing H hceil hab hac hbc hnoab (by have := hmin c; omega)

/-- If `M_H(w)` is a clique and `{w0, w1, w2}` is an independent triple disjoint from `w`,
    then `w` is adjacent to at least two of `{w0, w1, w2}`. -/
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
  cases a0 : H.adj w w0 <;> cases a1 : H.adj w w1 <;> cases a2 : H.adj w w2
  · exfalso; have := hclq w0 w1 hw0 hw1 h01 a0 a1; rw [hi01] at this; exact Bool.false_ne_true this
  · exfalso; have := hclq w0 w1 hw0 hw1 h01 a0 a1; rw [hi01] at this; exact Bool.false_ne_true this
  · exfalso; have := hclq w0 w2 hw0 hw2 h02 a0 a2; rw [hi02] at this; exact Bool.false_ne_true this
  · simp
  · exfalso; have := hclq w1 w2 hw1 hw2 h12 a1 a2; rw [hi12] at this; exact Bool.false_ne_true this
  · simp
  · simp
  · simp

/-- Exact degree profiles of `I_2` at `e(H) = 80` (`d0 + d1 + d2 ≤ 25`, `8 ≤ d0 ≤ d1 ≤ d2`). -/
theorem bucket2_I2_deg_profiles_e80 {d0 d1 d2 : Nat}
    (h0 : 8 ≤ d0) (h01 : d0 ≤ d1) (h12 : d1 ≤ d2) (hsum : d0 + d1 + d2 ≤ 25) :
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 8) ∨ (d0 = 8 ∧ d1 = 8 ∧ d2 = 9) := by
  omega

/-- Exact degree profiles of `I_2` at `e(H) = 79` (`d0 + d1 + d2 ≤ 26`, `8 ≤ d0 ≤ d1 ≤ d2`). -/
theorem bucket2_I2_deg_profiles_e79 {d0 d1 d2 : Nat}
    (h0 : 8 ≤ d0) (h01 : d0 ≤ d1) (h12 : d1 ≤ d2) (hsum : d0 + d1 + d2 ≤ 26) :
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 8) ∨
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 9) ∨
    (d0 = 8 ∧ d1 = 8 ∧ d2 = 10) ∨
    (d0 = 8 ∧ d1 = 9 ∧ d2 = 9) := by
  omega

/-! ## Section 3: Lemma H.2 — Exact Recursive Gallai Peel of `M = H - I_2` (14v) -/

/-- Kernel-checked exact edge lower bounds for 8-critical graphs on `r ∈ {8..14}` vertices. -/
theorem gallai_k8_exact_table :
    gallaiMinE 8 8  = some 28 ∧
    gallaiMinE 8 9  = none    ∧
    gallaiMinE 8 10 = some 40 ∧
    gallaiMinE 8 11 = some 45 ∧
    gallaiMinE 8 12 = some 49 ∧
    gallaiMinE 8 13 = some 52 ∧
    gallaiMinE 8 14 = some 54 := by
  decide

/-- **Lemma H.2a (Exact Gallai Peel of `M = H - I_2`):**
    If `M` (`14`v, `δ(M) ≥ 5`, `e(M) ≤ 56`) contains an `8`-critical subgraph `C` on
    `r ∈ {8..14}` vertices, then `r ∈ {8, 10, 14}` (`r = 9` has no `8`-critical graph;
    `r = 11, 12, 13` force `e(M) ≥ 57, 58, 57 > 56`). -/
theorem lemma_H2_gallai_peel_survivors {r eC : Nat}
    (hr_lo : 8 ≤ r) (hr_hi : r ≤ 14)
    (heC : gallaiMinE 8 r = some eC)
    (heM : eC + extraEdgeLB14 r ≤ 56) :
    r = 8 ∨ r = 10 ∨ r = 14 := by
  have ht := gallai_k8_exact_table
  have hcases : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [ht.2.1] at heC; cases heC
  · exact Or.inr (Or.inl rfl)
  · rw [ht.2.2.2.1] at heC; cases heC; simp [extraEdgeLB14] at heM
  · rw [ht.2.2.2.2.1] at heC; cases heC; simp [extraEdgeLB14] at heM
  · rw [ht.2.2.2.2.2.1] at heC; cases heC; simp [extraEdgeLB14] at heM
  · exact Or.inr (Or.inr rfl)

/-- Check that at `r = 14`, the ONLY Gallai join `(k1, n1) ∨ (k2, n2)` (`1 ≤ k1 ≤ 4`,
    `k1 + k2 = 8`, `n1 + n2 = 14`) with `e(C) ≤ 56` is `k1 = 1, n1 = 1` (`K_1 ∨ B_13`). -/
private def checkR14UniqueApexJoin : Bool :=
  (List.range 4).all fun i =>
    let k1 := i + 1
    let k2 := 8 - k1
    (List.range 15).all fun n1 =>
      if n1 < k1 || 14 < n1 + k2 then true
      else
        let n2 := 14 - n1
        match gallaiMinE k1 n1, gallaiMinE k2 n2 with
        | some e1, some e2 =>
          if e1 + e2 + n1 * n2 ≤ 56 then (k1 == 1 && n1 == 1) else true
        | _, _ => true

private theorem checkR14UniqueApexJoin_true : checkR14UniqueApexJoin = true := by decide

/-- **Lemma H.2b (`r = 14` Uniquely Forces an Apex Vertex in `M`):**
    Any Gallai join `A ∨ B` of an `8`-critical graph on `14` vertices (`1 ≤ k1 ≤ 4` by
    symmetry `k1 ≤ k2`) with `e(A ∨ B) ≤ 56` satisfies `k1 = 1 ∧ n1 = 1`, i.e., `M = K_1 ∨ B_13`. -/
theorem lemma_H2_r14_unique_join_has_apex {k1 k2 n1 n2 e1 e2 : Nat}
    (hk1 : 1 ≤ k1) (hk1_le : k1 ≤ 4) (hksum : k1 + k2 = 8)
    (hn1 : k1 ≤ n1) (hn2 : k2 ≤ n2) (hnsum : n1 + n2 = 14)
    (he1 : gallaiMinE k1 n1 = some e1)
    (he2 : gallaiMinE k2 n2 = some e2)
    (hbud : e1 + e2 + n1 * n2 ≤ 56) :
    k1 = 1 ∧ n1 = 1 := by
  have hi := list_all_range checkR14UniqueApexJoin_true (by omega : k1 - 1 < 4)
  have hj := list_all_range hi (by omega : n1 < 15)
  have hk1_eq : k1 - 1 + 1 = k1 := by omega
  have hk2_eq : 8 - k1 = k2 := by omega
  have hn2_eq : 14 - n1 = n2 := by omega
  have hcond : (n1 < k1 || 14 < n1 + k2) = false := by
    cases h1 : decide (n1 < k1)
    · cases h2 : decide (14 < n1 + k2)
      · rfl
      · exfalso; have := of_decide_eq_true h2; omega
    · exfalso; have := of_decide_eq_true h1; omega
  dsimp only at hj
  rw [hk1_eq, hk2_eq] at hj
  have hnot : ¬ (n1 < k1 || 14 < n1 + k2) = true := by rw [hcond]; exact Bool.false_ne_true
  have hite : (if (n1 < k1 || 14 < n1 + k2) = true then true
      else match gallaiMinE k1 n1, gallaiMinE k2 (14 - n1) with
        | some e1, some e2 => if e1 + e2 + n1 * (14 - n1) ≤ 56 then (k1 == 1 && n1 == 1) else true
        | _, _ => true) =
      (match gallaiMinE k1 n1, gallaiMinE k2 (14 - n1) with
        | some e1, some e2 => if e1 + e2 + n1 * (14 - n1) ≤ 56 then (k1 == 1 && n1 == 1) else true
        | _, _ => true) :=
    ite_eq_right (fun h => absurd h hnot)
  rw [hite, hn2_eq, he1, he2] at hj
  simp only [hbud, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hj
  exact hj

/-! ## Section 4: Lemma H.3 — Zero-Computer Eliminations (`r = 14` and `r = 10`) -/

/-- **Lemma H.3a (`r = 14` Impossible for Both `e = 79` and `e = 80`):**
    On a 17-vertex graph `H` with `δ(H) ≥ 8`, `Δ(H) ≤ 14`, cascading triple degree-sum
    ceiling `≤ 26`, and an independent triple `I_2 = {w0, w1, w2}`, no vertex `u* ∉ I_2`
    can be adjacent to all 13 vertices of `V(H) \ ({u*} ∪ I_2)`: otherwise `deg_H(u*) = 14`
    (since `u*` has ≥ 1 neighbor in `I_2` and `deg_H(u*) ≤ 14`), so `u*` misses two vertices
    `w_a, w_b ∈ I_2`, forming an independent triple `{u*, w_a, w_b}` of degree sum ≥ `30 > 26`. -/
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
  -- Show deg_H(u) ≥ 13 + (number of neighbors of u in {w0, w1, w2})
  -- First, count the 13 vertices outside {u, w0, w1, w2}:
  let isM : Fin 17 → Bool := fun v => (v != u) && (v != w0) && (v != w1) && (v != w2)
  have h17 : countFin (fun _ : Fin 17 => true) = 17 := countFin_all_true 17
  have e1 := countFin_erase (fun _ : Fin 17 => true) u rfl
  have e2 := countFin_erase (fun v : Fin 17 => true && (v != u)) w0 (by
    have : (w0 == u) = false := beq_false_of_ne hu0.symm; simp [bne, this])
  have e3 := countFin_erase (fun v : Fin 17 => true && (v != u) && (v != w0)) w1 (by
    have h1 : (w1 == u) = false := beq_false_of_ne hu1.symm
    have h2 : (w1 == w0) = false := beq_false_of_ne h01.symm
    simp [bne, h1, h2])
  have e4 := countFin_erase (fun v : Fin 17 => true && (v != u) && (v != w0) && (v != w1)) w2 (by
    have h1 : (w2 == u) = false := beq_false_of_ne hu2.symm
    have h2 : (w2 == w0) = false := beq_false_of_ne h02.symm
    have h3 : (w2 == w1) = false := beq_false_of_ne h12.symm
    simp [bne, h1, h2, h3])
  have hisM : countFin isM = 13 := by
    have hc : countFin isM = countFin (fun v : Fin 17 => true && (v != u) && (v != w0) && (v != w1) && (v != w2)) :=
      countFin_congr fun v => by simp [isM]
    omega
  -- Split deg H u into neighbors in M and neighbors in {w0, w1, w2}
  have hsplit := countFin_split isM (fun v => H.adj u v)
  have hM_adj : countFin (fun v => isM v && H.adj u v) = countFin isM := by
    apply countFin_congr
    intro v
    cases hm : isM v
    · rfl
    · simp only [isM, Bool.and_eq_true, bne_iff_ne] at hm
      rw [hapex v hm.1.1.1 hm.1.1.2 hm.1.2 hm.2]; rfl
  have hM_ge : 13 ≤ deg H u := by
    unfold deg; omega
  -- Case split on whether u hits ≥ 2 vertices of {w0, w1, w2}:
  -- If u misses any pair (wa, wb) in I_2, then {u, wa, wb} has deg sum ≥ 13 + 8 + 8 = 29 > 26!
  cases a0 : H.adj u w0 <;> cases a1 : H.adj u w1 <;> cases a2 : H.adj u w2
  · have := hceil u w0 w1 hu0 hu1 h01 a0 a1 hi01; have := hmin w0; have := hmin w1; omega
  · have := hceil u w0 w1 hu0 hu1 h01 a0 a1 hi01; have := hmin w0; have := hmin w1; omega
  · have := hceil u w0 w2 hu0 hu2 h02 a0 a2 hi02; have := hmin w0; have := hmin w2; omega
  · -- hits w1 and w2: deg H u ≥ 13 + 2 = 15 > 14!
    have h2 : countFin (fun v : Fin 17 => !(isM v) && H.adj u v) ≥ 2 := by
      have p1 : (!(isM w1) && H.adj u w1) = true := by simp [isM, a1]
      have er1 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v) w1 p1
      have p2 : (!(isM w2) && H.adj u w2 && (w2 != w1)) = true := by
        have hne : (w2 == w1) = false := beq_false_of_ne h12.symm
        simp [isM, a2, bne, hne]
      have er2 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v && (v != w1)) w2 p2
      omega
    have hdu := hmax u
    unfold deg at hdu; omega
  · have := hceil u w1 w2 hu1 hu2 h12 a1 a2 hi12; have := hmin w1; have := hmin w2; omega
  · -- hits w0 and w2: deg H u ≥ 15 > 14!
    have h2 : countFin (fun v : Fin 17 => !(isM v) && H.adj u v) ≥ 2 := by
      have p1 : (!(isM w0) && H.adj u w0) = true := by simp [isM, a0]
      have er1 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v) w0 p1
      have p2 : (!(isM w2) && H.adj u w2 && (w2 != w0)) = true := by
        have hne : (w2 == w0) = false := beq_false_of_ne h02.symm
        simp [isM, a2, bne, hne]
      have er2 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v && (v != w0)) w2 p2
      omega
    have hdu := hmax u
    unfold deg at hdu; omega
  · -- hits w0 and w1: deg H u ≥ 15 > 14!
    have h2 : countFin (fun v : Fin 17 => !(isM v) && H.adj u v) ≥ 2 := by
      have p1 : (!(isM w0) && H.adj u w0) = true := by simp [isM, a0]
      have er1 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v) w0 p1
      have p2 : (!(isM w1) && H.adj u w1 && (w1 != w0)) = true := by
        have hne : (w1 == w0) = false := beq_false_of_ne h01.symm
        simp [isM, a1, bne, hne]
      have er2 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v && (v != w0)) w1 p2
      omega
    have hdu := hmax u
    unfold deg at hdu; omega
  · -- hits w0, w1, w2: deg H u ≥ 15 > 14!
    have h2 : countFin (fun v : Fin 17 => !(isM v) && H.adj u v) ≥ 2 := by
      have p1 : (!(isM w0) && H.adj u w0) = true := by simp [isM, a0]
      have er1 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v) w0 p1
      have p2 : (!(isM w1) && H.adj u w1 && (w1 != w0)) = true := by
        have hne : (w1 == w0) = false := beq_false_of_ne h01.symm
        simp [isM, a1, bne, hne]
      have er2 := countFin_erase (fun v : Fin 17 => !(isM v) && H.adj u v && (v != w0)) w1 p2
      omega
    have hdu := hmax u
    unfold deg at hdu; omega

/-- **Lemma H.3b (`r = 10` Impossible at `e(H) = 80`):**
    With `C = K_5 ∨ C_5 ⊆ M` (`e(C) = 40`), every `u ∈ K_5` has `deg_C(u) = 9` and
    `≥ 1` neighbor in `I_2`, hence `deg_H(u) ≥ 10`, hence by `cascading_e80_deg10_clique`
    every `u ∈ K_5` hits `≥ 2` vertices of `I_2`, so `e(I_2, K_5) ≥ 10`. Also `e(I_2, C_5) ≥ 5`.
    Then `e(R, C) + e(I_2, R) + e(R) ≤ 80 - 40 - 15 = 25`, while `∑_{r ∈ R} deg_H(r) ≥ 32`
    forces `32 ≤ 25 + e(R) ≤ 31`, contradiction. -/
theorem lemma_H3_r10_e80_impossible
    {eC eI2K5 eI2C5 eRC eI2R eR : Nat}
    (heC : eC = 40)
    (hI2K5 : 10 ≤ eI2K5)
    (hI2C5 : 5 ≤ eI2C5)
    (hsumH : eC + eI2K5 + eI2C5 + eRC + eI2R + eR ≤ 80)
    (hdegR : 32 ≤ eRC + eI2R + 2 * eR)
    (heR : eR ≤ 6) :
    False := by
  omega

/-- **Lemma H.3c (`r = 10` at `e(H) = 79`: Exact `e(R)` and `k_1` Bounds):**
    Let `k_1 ≤ 5` be the number of vertices `u ∈ K_5` with `|N_H(u) ∩ I_2| = 1`.
    Then `e(I_2, K_5) ≥ 10 - k_1`, forcing `k_1 + e(R) ≥ 8`, hence `e(R) ∈ {5, 6}` and `k_1 ≥ 2`. -/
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
  omega

/-- **Lemma H.3d (`r = 10`, `e(H) = 79`, `e(R) = 5` Exact Tight Equalities):**
    When `e(R) = 5`, `e(I_2, M) ≥ 24` forces `e(M) ≤ 55`, hence `e(R, C) ≤ 10`;
    meanwhile `e(I_2, R) ≤ 12` and `∑_{R} deg_H ≥ 32` force `e(R, C) ≥ 10`, locking
    ALL equalities simultaneously: `e(R, C) = 10`, `e(I_2, R) = 12`, `e(I_2, M) = 24`,
    `e(I_2, C) = 12`, `k_1 ≥ 3`, and `deg_C(w) = 4` for every `w ∈ I_2`! -/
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
  omega

/-- **Lemma H.3e (`r = 10`, `e(H) = 79`, `e(R) = 5` Constructive Proper 8-Coloring of `H`):**
    Suppose `V(H)` is partitioned into `C` (`K_5 ∨ C_5`, properly `8`-colored by `colC`
    using colors `0, 1, 2` exclusively on three isolated vertices `u0, u1, u2 ∈ K_5` that
    have zero edges to `R`), `R = {r0, r1, r2, r3}` with non-edge `{r0, r1}`, and
    independent triple `I_2` where every `w ∈ I_2` has at most `4` neighbors in `C`.
    Then `H` admits a valid proper 8-coloring `c : Fin 17 → Fin 8` (contradicting `χ(H) ≥ 9`)! -/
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
  -- For each w ∈ I_2, pick a free color in {3, 4, 5, 6, 7} via `exists_false_of_countFin_lt`:
  have hfree : ∀ w : Fin 17, 14 ≤ w.val →
      ∃ c5 : Fin 5, ∀ v : Fin 17, v.val < 10 → H.adj w v = true →
        colC v ≠ ⟨c5.val + 3, by omega⟩ := by
    intro w hw
    obtain ⟨c5, hc5⟩ := exists_false_of_countFin_lt _ (hdegC_I2 w hw)
    refine ⟨c5, ?_⟩
    intro v hv hadj heq
    have hmem : v ∈ List.finRange 17 := List.mem_finRange v
    have htrue : (decide (v.val < 10) && H.adj w v && (colC v == ⟨c5.val + 3, by omega⟩)) = true := by
      simp [hv, hadj, heq]
    have hany : (List.finRange 17).any (fun x => decide (x.val < 10) && H.adj w x &&
        (colC x == ⟨c5.val + 3, by omega⟩)) = true :=
      List.any_eq_true.mpr ⟨v, hmem, htrue⟩
    rw [hany] at hc5
    exact Bool.false_ne_true hc5.symm
  obtain ⟨c14, hc14⟩ := hfree ⟨14, by omega⟩ (by decide)
  obtain ⟨c15, hc15⟩ := hfree ⟨15, by omega⟩ (by decide)
  obtain ⟨c16, hc16⟩ := hfree ⟨16, by omega⟩ (by decide)
  -- Define the explicit 8-coloring `col`:
  let col : Fin 17 → Fin 8 := fun v =>
    if v.val < 10 then colC v
    else if v.val = 10 || v.val = 11 then ⟨0, by omega⟩
    else if v.val = 12 then ⟨1, by omega⟩
    else if v.val = 13 then ⟨2, by omega⟩
    else if v.val = 14 then ⟨c14.val + 3, by omega⟩
    else if v.val = 15 then ⟨c15.val + 3, by omega⟩
    else ⟨c16.val + 3, by omega⟩
  refine ⟨col, ?_⟩
  intro u v hadj heq
  have hne : u ≠ v := by intro h; subst h; rw [H.loopless] at hadj; exact Bool.false_ne_true hadj
  -- Symmetric helper for a vertex in `C` (`a.val < 10`) adjacent to `R` (`10 ≤ b.val < 14`)
  have hCR : ∀ a b : Fin 17, a.val < 10 → 10 ≤ b.val → b.val < 14 →
      H.adj a b = true → col a ≠ col b := by
    intro a b ha hb1 hb2 hab heq'
    have hcolA : col a = colC a := by simp [col, ha]
    rw [hcolA] at heq'
    have hcases : b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 := by omega
    rcases hcases with hb | hb | hb | hb
    · have hcolB : col b = ⟨0, by omega⟩ := by simp [col, hb]
      rw [hcolB] at heq'
      have ha0 : a = ⟨0, by omega⟩ := Fin.ext (hc0 a ha heq')
      rw [ha0, hiso0 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · have hcolB : col b = ⟨0, by omega⟩ := by simp [col, hb]
      rw [hcolB] at heq'
      have ha0 : a = ⟨0, by omega⟩ := Fin.ext (hc0 a ha heq')
      rw [ha0, hiso0 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · have hcolB : col b = ⟨1, by omega⟩ := by simp [col, hb]
      rw [hcolB] at heq'
      have ha1 : a = ⟨1, by omega⟩ := Fin.ext (hc1 a ha heq')
      rw [ha1, hiso1 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · have hcolB : col b = ⟨2, by omega⟩ := by simp [col, hb]
      rw [hcolB] at heq'
      have ha2 : a = ⟨2, by omega⟩ := Fin.ext (hc2 a ha heq')
      rw [ha2, hiso2 b hb1 hb2] at hab; exact Bool.false_ne_true hab
  -- Helper for `C` adjacent to `I_2`
  have hCI : ∀ a b : Fin 17, a.val < 10 → 14 ≤ b.val → H.adj a b = true → col a ≠ col b := by
    intro a b ha hb hab heq'
    have hcolA : col a = colC a := by simp [col, ha]
    rw [hcolA] at heq'
    have hba : H.adj b a = true := by rw [H.symm]; exact hab
    have hcases : b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
    rcases hcases with hb' | hb' | hb'
    · have hcolB : col b = ⟨c14.val + 3, by omega⟩ := by simp [col, hb']
      rw [hcolB] at heq'
      have hb_eq : b = ⟨14, by omega⟩ := Fin.ext hb'
      rw [hb_eq] at hba
      exact hc14 a ha hba heq'
    · have hcolB : col b = ⟨c15.val + 3, by omega⟩ := by simp [col, hb']
      rw [hcolB] at heq'
      have hb_eq : b = ⟨15, by omega⟩ := Fin.ext hb'
      rw [hb_eq] at hba
      exact hc15 a ha hba heq'
    · have hcolB : col b = ⟨c16.val + 3, by omega⟩ := by simp [col, hb']
      rw [hcolB] at heq'
      have hb_eq : b = ⟨16, by omega⟩ := Fin.ext hb'
      rw [hb_eq] at hba
      exact hc16 a ha hba heq'
  -- Helper for `R` (`col < 3`) vs `I_2` (`col ≥ 3`)
  have hRI : ∀ a b : Fin 17, 10 ≤ a.val → a.val < 14 → 14 ≤ b.val → col a ≠ col b := by
    intro a b ha1 ha2 hb heq'
    have hva : (col a).val < 3 := by
      have hc : a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 := by omega
      rcases hc with h | h | h | h <;> simp [col, h]
    have hvb : 3 ≤ (col b).val := by
      have hc : b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
      rcases hc with h | h | h <;> simp [col, h]
    rw [heq'] at hva; omega
  -- Case split on which block u and v belong to:
  by_cases huC : u.val < 10
  · by_cases hvC : v.val < 10
    · simp only [col, huC, hvC, ↓reduceIte] at heq
      exact hcolC_prop u v huC hvC hadj heq
    · by_cases hvR : v.val < 14
      · exact hCR u v huC (by omega) hvR hadj heq
      · exact hCI u v huC (by omega) hadj heq
  · by_cases huR : u.val < 14
    · by_cases hvC : v.val < 10
      · exact hCR v u hvC (by omega) huR (by rw [H.symm]; exact hadj) heq.symm
      · by_cases hvR : v.val < 14
        · -- Both u, v ∈ R = {10, 11, 12, 13}: only 10 and 11 share color 0, and they are non-adjacent!
          have hu_c : u.val = 10 ∨ u.val = 11 ∨ u.val = 12 ∨ u.val = 13 := by omega
          have hv_c : v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by omega
          rcases hu_c with h1 | h1 | h1 | h1 <;> rcases hv_c with h2 | h2 | h2 | h2
          · exact hne (Fin.ext (by omega))
          · have hu_eq : u = ⟨10, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨11, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, hno_r01] at hadj; exact Bool.false_ne_true hadj
          · simp [col, h1, h2] at heq
          · simp [col, h1, h2] at heq
          · have hu_eq : u = ⟨11, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨10, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, H.symm, hno_r01] at hadj; exact Bool.false_ne_true hadj
          · exact hne (Fin.ext (by omega))
          · simp [col, h1, h2] at heq
          · simp [col, h1, h2] at heq
          · simp [col, h1, h2] at heq
          · simp [col, h1, h2] at heq
          · exact hne (Fin.ext (by omega))
          · simp [col, h1, h2] at heq
          · simp [col, h1, h2] at heq
          · simp [col, h1, h2] at heq
          · simp [col, h1, h2] at heq
          · exact hne (Fin.ext (by omega))
        · exact hRI u v (by omega) huR (by omega) heq
    · by_cases hvC : v.val < 10
      · exact hCI v u hvC (by omega) (by rw [H.symm]; exact hadj) heq.symm
      · by_cases hvR : v.val < 14
        · exact hRI v u (by omega) hvR (by omega) heq.symm
        · -- Both u, v ∈ I_2 = {14, 15, 16}, which is independent!
          have hu_c : u.val = 14 ∨ u.val = 15 ∨ u.val = 16 := by omega
          have hv_c : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
          rcases hu_c with h1 | h1 | h1 <;> rcases hv_c with h2 | h2 | h2
          · exact hne (Fin.ext (by omega))
          · have hu_eq : u = ⟨14, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨15, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, hi_01] at hadj; exact Bool.false_ne_true hadj
          · have hu_eq : u = ⟨14, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨16, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, hi_02] at hadj; exact Bool.false_ne_true hadj
          · have hu_eq : u = ⟨15, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨14, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, H.symm, hi_01] at hadj; exact Bool.false_ne_true hadj
          · exact hne (Fin.ext (by omega))
          · have hu_eq : u = ⟨15, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨16, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, hi_12] at hadj; exact Bool.false_ne_true hadj
          · have hu_eq : u = ⟨16, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨14, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, H.symm, hi_02] at hadj; exact Bool.false_ne_true hadj
          · have hu_eq : u = ⟨16, by omega⟩ := Fin.ext h1
            have hv_eq : v = ⟨15, by omega⟩ := Fin.ext h2
            rw [hu_eq, hv_eq, H.symm, hi_12] at hadj; exact Bool.false_ne_true hadj
          · exact hne (Fin.ext (by omega))

/-! ## Section 5: Graph-Level Infrastructure, Bucket 1 Bridges & Bucket 2 Eliminations -/

private theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [sumFin, h ⟨0, Nat.zero_lt_succ _⟩]
    rw [sumFin_congr (fun i => h i.succ)]

private theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Nat),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumFin]
    have ih := sumFin_add (fun i => f i.succ) (fun i => g i.succ)
    omega

private theorem sumFin_zero : ∀ (n : Nat), sumFin (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumFin, sumFin_zero n]

private theorem sumFin_const : ∀ (n c : Nat), sumFin (fun _ : Fin n => c) = n * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
    simp only [sumFin, sumFin_const n c, Nat.succ_mul]
    omega

private theorem sumFin_le_of_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, f, g, h => by
    simp only [sumFin]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have ih := sumFin_le_of_le (fun i => h i.succ)
    omega

private theorem sumFin_eq_countFin : ∀ {n : Nat} (p : Fin n → Bool),
    sumFin (fun i => if p i then 1 else 0) = countFin p
  | 0, _ => rfl
  | _ + 1, p => by
    simp only [sumFin, countFin, sumFin_eq_countFin (fun i => p i.succ)]

private theorem sumFin_swap : ∀ {m n : Nat} (f : Fin m → Fin n → Nat),
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j))
  | 0, n, _ => by simp [sumFin, sumFin_zero]
  | m + 1, n, f => by
    simp only [sumFin]
    have ih := sumFin_swap (fun i : Fin m => fun j : Fin n => f i.succ j)
    rw [ih, ← sumFin_add]

private theorem sumFin_singleton : ∀ {n : Nat} (w : Fin n) (g : Fin n → Nat),
    sumFin (fun i : Fin n => if i == w then g i else 0) = g w
  | 0, w, _ => Fin.elim0 w
  | n + 1, ⟨0, _⟩, g => by
    simp only [sumFin]
    have h00 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨0, Nat.zero_lt_succ n⟩) = true := by
      simp [BEq.beq]
    simp only [h00, ↓reduceIte]
    have hz : sumFin (fun i : Fin n => if i.succ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) then g i.succ else 0) = 0 := by
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero n
      · intro i; simp [BEq.beq, Fin.succ]
    omega
  | n + 1, ⟨k + 1, hk⟩, g => by
    simp only [sumFin]
    have hne : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨k + 1, hk⟩) = false := by
      simp [BEq.beq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hc : sumFin (fun i : Fin n => if i.succ == (⟨k + 1, hk⟩ : Fin (n + 1)) then g i.succ else 0) =
        sumFin (fun i : Fin n => if i == (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) then g i.succ else 0) := by
      apply sumFin_congr; intro i
      cases i; simp [BEq.beq, Fin.succ]
    rw [hc, sumFin_singleton]; rfl

private theorem sumFin_split {n : Nat} (p : Fin n → Bool) (g : Fin n → Nat) :
    sumFin (fun i => if p i then g i else 0) +
    sumFin (fun i => if !(p i) then g i else 0) = sumFin g := by
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  cases p i <;> simp

private theorem sumFin_erase {n : Nat} (g : Fin n → Nat) (w : Fin n) :
    sumFin (fun i => if i != w then g i else 0) + g w = sumFin g := by
  have hs := sumFin_split (fun i => i != w) g
  have h2 : sumFin (fun i => if !(i != w) then g i else 0) =
      sumFin (fun i => if i == w then g i else 0) := by
    apply sumFin_congr; intro i
    cases h : (i == w) <;> simp [bne, h]
  rw [h2, sumFin_singleton] at hs
  exact hs

private theorem sumFin_erase_masked {n : Nat} (p : Fin n → Bool) (g : Fin n → Nat)
    (w : Fin n) (hw : p w = true) :
    sumFin (fun i => if p i && (i != w) then g i else 0) + g w =
    sumFin (fun i => if p i then g i else 0) := by
  have := sumFin_erase (fun i => if p i then g i else 0) w
  simp only [hw, ↓reduceIte] at this
  have hc : sumFin (fun i => if i != w then (if p i then g i else 0) else 0) =
      sumFin (fun i => if p i && (i != w) then g i else 0) := by
    apply sumFin_congr; intro i
    cases p i <;> cases (i != w) <;> simp
  omega

private theorem sumFin_point_le {n : Nat} (g : Fin n → Nat) (w : Fin n) :
    g w ≤ sumFin g := by
  have := sumFin_erase g w; omega

private theorem sumFin_masked_point_le {n : Nat} (p : Fin n → Bool) (g : Fin n → Nat)
    (w : Fin n) (hw : p w = true) :
    g w ≤ sumFin (fun i => if p i then g i else 0) := by
  have := sumFin_erase_masked p g w hw; omega

private theorem exists_of_sumFin_lt {n : Nat} (f : Fin n → Nat) (c : Nat)
    (h : sumFin f < n * c) : ∃ i : Fin n, f i < c := by
  by_cases hex : ∃ i : Fin n, f i < c
  · exact hex
  · exfalso
    have hall : ∀ i : Fin n, c ≤ f i := fun i =>
      Nat.le_of_not_lt (fun hlt => hex ⟨i, hlt⟩)
    have hle := sumFin_le_of_le hall
    rw [sumFin_const] at hle
    omega

private theorem even_sumFin_adj {n : Nat} (G : FinGraph n) :
    (sumFin (fun u => sumFin (fun v => if G.adj u v then 1 else 0))) % 2 = 0 := by
  have aux : ∀ m : Nat, ∀ (adj : Fin m → Fin m → Bool),
      (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
      (sumFin (fun u => sumFin (fun v => if adj u v then 1 else 0))) % 2 = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro adj hloop hsym
      simp only [sumFin, hloop ⟨0, Nat.zero_lt_succ m⟩, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsplit : sumFin (fun i : Fin m =>
          (if adj i.succ ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
          sumFin (fun j : Fin m => if adj i.succ j.succ then 1 else 0)) =
          sumFin (fun i : Fin m => if adj i.succ ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
          sumFin (fun i : Fin m => sumFin (fun j : Fin m => if adj i.succ j.succ then 1 else 0)) :=
        sumFin_add _ _
      rw [hsplit]
      have hrow : sumFin (fun i : Fin m => if adj i.succ ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) =
          sumFin (fun j : Fin m => if adj ⟨0, Nat.zero_lt_succ m⟩ j.succ then 1 else 0) :=
        sumFin_congr (fun i => by rw [hsym])
      have hih := ih (fun i j => adj i.succ j.succ) (fun i => hloop i.succ) (fun i j => hsym i.succ j.succ)
      omega
  exact aux n G.adj G.loopless G.symm

private theorem even_edgeCount2 {n : Nat} (G : FinGraph n) : edgeCount2 G % 2 = 0 := by
  unfold edgeCount2
  have hc : sumFin (fun u => deg G u) =
      sumFin (fun u => sumFin (fun v => if G.adj u v then 1 else 0)) :=
    sumFin_congr (fun u => (sumFin_eq_countFin (fun v => G.adj u v)).symm)
  rw [hc]
  exact even_sumFin_adj G

private theorem even_sumFin_masked_adj {n : Nat} (G : FinGraph n) (A : Fin n → Bool) :
    (sumFin (fun u => if A u then degIn G A u else 0)) % 2 = 0 := by
  let adj' : Fin n → Fin n → Bool := fun u v => A u && A v && G.adj u v
  let G' : FinGraph n := {
    adj := adj'
    loopless := fun u => by simp [adj', G.loopless]
    symm := fun u v => by
      simp only [adj', G.symm u v]
      cases A u <;> cases A v <;> cases G.adj v u <;> rfl
  }
  have hc : sumFin (fun u => if A u then degIn G A u else 0) = edgeCount2 G' := by
    unfold edgeCount2
    apply sumFin_congr; intro u
    unfold degIn deg
    cases hu : A u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : countFin (fun v => G'.adj u v) = 0 :=
        countFin_eq_zero_iff.mpr (fun v => by simp [G', adj', hu])
      exact hz.symm
    · simp only [↓reduceIte]
      exact countFin_congr (fun v => by simp [G', adj', hu])
  rw [hc]
  exact even_edgeCount2 G'

private theorem degIn_symm_sum {n : Nat} (G : FinGraph n) (A B : Fin n → Bool) :
    sumFin (fun u => if A u then degIn G B u else 0) =
    sumFin (fun v => if B v then degIn G A v else 0) := by
  have hl : sumFin (fun u => if A u then degIn G B u else 0) =
      sumFin (fun u => sumFin (fun v => if A u && B v && G.adj u v then 1 else 0)) := by
    apply sumFin_congr; intro u
    unfold degIn
    cases hu : A u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact (sumFin_zero n).symm
      · intro v; simp
    · simp only [↓reduceIte, ← sumFin_eq_countFin]
      apply sumFin_congr; intro v
      simp
  have hr : sumFin (fun v => if B v then degIn G A v else 0) =
      sumFin (fun v => sumFin (fun u => if A u && B v && G.adj u v then 1 else 0)) := by
    apply sumFin_congr; intro v
    unfold degIn
    cases hv : B v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact (sumFin_zero n).symm
      · intro u; simp
    · simp only [↓reduceIte, ← sumFin_eq_countFin]
      apply sumFin_congr; intro u
      rw [G.symm u v]
      cases A u <;> cases G.adj v u <;> simp
  rw [hl, hr, sumFin_swap]

private def inImg {m n : Nat} (emb : Fin m → Fin n) (x : Fin n) : Bool :=
  (List.finRange m).any (fun i => emb i == x)

private theorem inImg_iff {m n : Nat} (emb : Fin m → Fin n) (x : Fin n) :
    inImg emb x = true ↔ ∃ i : Fin m, emb i = x := by
  unfold inImg
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, beq_iff_eq.mp hi⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, by simp⟩

private theorem sumFin_inj_img : ∀ {m n : Nat} (emb : Fin m → Fin n),
    (∀ i j : Fin m, emb i = emb j → i = j) →
    ∀ g : Fin n → Nat,
    sumFin (fun i : Fin m => g (emb i)) = sumFin (fun x : Fin n => if inImg emb x then g x else 0)
  | 0, n, _, _, g => by
    simp only [sumFin]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact (sumFin_zero n).symm
    · intro x
      have hf : inImg (fun i : Fin 0 => Fin.elim0 i) x = false := by
        cases h : inImg (fun i : Fin 0 => Fin.elim0 i) x
        · rfl
        · obtain ⟨i, _⟩ := (inImg_iff _ x).mp h; exact Fin.elim0 i
      have : ∀ (e : Fin 0 → Fin n), inImg e x = false := fun e => by
        cases h : inImg e x
        · rfl
        · obtain ⟨i, _⟩ := (inImg_iff e x).mp h; exact Fin.elim0 i
      simp [this]
  | m + 1, n, emb, hinj, g => by
    simp only [sumFin]
    let e0 := emb ⟨0, Nat.zero_lt_succ m⟩
    let tail : Fin m → Fin n := fun i => emb i.succ
    have htinj : ∀ i j : Fin m, tail i = tail j → i = j := fun i j h => by
      have := hinj i.succ j.succ h
      exact Fin.succ_inj.mp this
    have ih := sumFin_inj_img tail htinj g
    rw [ih]
    have hnot : inImg tail e0 = false := by
      cases h : inImg tail e0
      · rfl
      · obtain ⟨j, hj⟩ := (inImg_iff tail e0).mp h
        have heq := hinj j.succ ⟨0, Nat.zero_lt_succ m⟩ hj
        exact absurd (congrArg Fin.val heq) (Nat.succ_ne_zero j.val)
    have hcongr : sumFin (fun x : Fin n => if inImg emb x then g x else 0) =
        sumFin (fun x : Fin n => (if inImg emb x then g x else 0)) := rfl
    have he0_in : inImg emb e0 = true := (inImg_iff emb e0).mpr ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩
    have her := sumFin_erase_masked (inImg emb) g e0 he0_in
    have htail_eq : sumFin (fun x : Fin n => if inImg emb x && (x != e0) then g x else 0) =
        sumFin (fun x : Fin n => if inImg tail x then g x else 0) := by
      apply sumFin_congr; intro x
      have hiff : (inImg emb x && (x != e0)) = inImg tail x := by
        cases h1 : (inImg emb x && (x != e0)) <;> cases h2 : inImg tail x
        · rfl
        · exfalso
          obtain ⟨j, hj⟩ := (inImg_iff tail x).mp h2
          have hx_in : inImg emb x = true := (inImg_iff emb x).mpr ⟨j.succ, hj⟩
          have hx_ne : x ≠ e0 := fun heq => by
            rw [heq] at hj
            have ht : inImg tail e0 = true := (inImg_iff tail e0).mpr ⟨j, hj⟩
            rw [ht] at hnot; exact Bool.false_ne_true hnot.symm
          simp [hx_in, bne_iff_ne.mpr hx_ne] at h1
        · exfalso
          have ⟨hx_in, hx_ne⟩ := (Bool.and_eq_true _ _).mp h1
          obtain ⟨i, hi⟩ := (inImg_iff emb x).mp hx_in
          cases i using Fin.cases with
          | zero =>
            have : x = e0 := hi.symm
            exact (bne_iff_ne.mp hx_ne) this
          | succ j =>
            have : inImg tail x = true := (inImg_iff tail x).mpr ⟨j, hi⟩
            rw [this] at h2; exact Bool.false_ne_true h2.symm
        · rfl
      rw [hiff]
    change g e0 + sumFin (fun x : Fin n => if inImg tail x then g x else 0) = _
    omega

private theorem countFin_inImg_eq {m n : Nat} (emb : Fin m → Fin n)
    (hinj : ∀ i j : Fin m, emb i = emb j → i = j) :
    countFin (inImg emb) = m := by
  have h := sumFin_inj_img emb hinj (fun _ => 1)
  have hl : sumFin (fun _ : Fin m => 1) = m := by rw [sumFin_const, Nat.mul_one]
  have hr : sumFin (fun x : Fin n => if inImg emb x then 1 else 0) = countFin (inImg emb) :=
    sumFin_eq_countFin _
  omega

private theorem inImg_eq_mask {m n : Nat} (emb : Fin m → Fin n) (mask : Fin n → Bool)
    (hinj : ∀ i j : Fin m, emb i = emb j → i = j)
    (hsub : ∀ i : Fin m, mask (emb i) = true)
    (hcard : countFin mask = m) :
    ∀ x : Fin n, inImg emb x = mask x := by
  have hcnt := countFin_inImg_eq emb hinj
  have hsp := countFin_split (inImg emb) mask
  have h1 : countFin (fun x => inImg emb x && mask x) = countFin (inImg emb) := by
    apply countFin_congr; intro x
    cases h : inImg emb x
    · simp
    · obtain ⟨i, rfl⟩ := (inImg_iff emb x).mp h
      simp [hsub i]
  have hzero : countFin (fun x => !(inImg emb x) && mask x) = 0 := by omega
  have hall := countFin_eq_zero_iff.mp hzero
  intro x
  cases hx : inImg emb x
  · have hmx := hall x
    simp [hx] at hmx
    exact hmx.symm
  · obtain ⟨i, rfl⟩ := (inImg_iff emb x).mp hx
    exact (hsub i).symm

private theorem countFin_tripleMask {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    countFin (tripleMask a b c) + 3 = n := by
  have hall := countFin_all_true n
  have e1 := countFin_erase (fun _ : Fin n => true) a rfl
  have e2 := countFin_erase (fun x : Fin n => true && (x != a)) b (by
    simp [bne_iff_ne.mpr (Ne.symm hab)])
  have e3 := countFin_erase (fun x : Fin n => true && (x != a) && (x != b)) c (by
    simp [bne_iff_ne.mpr (Ne.symm hac), bne_iff_ne.mpr (Ne.symm hbc)])
  have hc : countFin (tripleMask a b c) =
      countFin (fun x : Fin n => true && (x != a) && (x != b) && (x != c)) :=
    countFin_congr (fun x => by simp [tripleMask])
  omega

private theorem triple_img_eq_mask {n m : Nat} (hnm : m + 3 = n)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (emb : Fin m → Fin n)
    (hinj : ∀ i j : Fin m, emb i = emb j → i = j)
    (havoid : ∀ i : Fin m, emb i ≠ a ∧ emb i ≠ b ∧ emb i ≠ c) :
    ∀ x : Fin n, inImg emb x = tripleMask a b c x := by
  have hsub : ∀ i : Fin m, tripleMask a b c (emb i) = true := fun i => by
    have ⟨h0, h1, h2⟩ := havoid i
    simp [tripleMask, bne_iff_ne.mpr h0, bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]
  have hcnt := countFin_tripleMask a b c hab hbc hac
  exact inImg_eq_mask emb (tripleMask a b c) hinj hsub (by omega)

private theorem filter_finRange_len : ∀ k (p : Fin k → Bool),
    ((List.finRange k).filter p).length = countFin p
  | 0, _ => rfl
  | k + 1, p => by
    have hmap : ((List.finRange k).map Fin.succ).filter p =
        ((List.finRange k).filter (fun i => p i.succ)).map Fin.succ := by
      rw [List.filter_map]; rfl
    have ih := filter_finRange_len k (fun i => p i.succ)
    rw [List.finRange_succ]
    cases hp : p ⟨0, Nat.zero_lt_succ k⟩
    · rw [List.filter_cons_of_neg (by simpa [Fin.zero_eta] using hp)]
      rw [hmap, List.length_map, ih]
      change countFin (fun i => p i.succ) = (if p ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + countFin (fun i => p i.succ)
      rw [hp]; simp
    · rw [List.filter_cons_of_pos (by simpa [Fin.zero_eta] using hp)]
      rw [List.length_cons, hmap, List.length_map, ih]
      change countFin (fun i => p i.succ) + 1 = (if p ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + countFin (fun i => p i.succ)
      rw [hp]; simp [Nat.add_comm]

private theorem nodup_get_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ (i j : Fin l.length), l.get i = l.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: xs, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | x :: xs, hnd, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    exfalso
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ∈ xs := List.get_mem xs _
    change x = xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ at heq
    rw [← heq] at hmem; exact hnot hmem
  | x :: xs, hnd, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    exfalso
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : xs.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ∈ xs := List.get_mem xs _
    change xs.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = x at heq
    rw [heq] at hmem; exact hnot hmem
  | _ :: xs, hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hsub := nodup_get_inj hxs ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
    exact Fin.ext (congrArg (fun z : Fin xs.length => z.val + 1) hsub)

private theorem exists_triple_complement {n m : Nat} (hnm : m + 3 = n)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ emb : Fin m → Fin n,
      (∀ i j : Fin m, emb i = emb j → i = j) ∧
      (∀ i : Fin m, emb i ≠ a ∧ emb i ≠ b ∧ emb i ≠ c) := by
  let l := (List.finRange n).filter (tripleMask a b c)
  have hnd : l.Nodup := (List.nodup_finRange n).filter _
  have hlen : l.length = m := by
    have := filter_finRange_len n (tripleMask a b c)
    have hcm := countFin_tripleMask a b c hab hbc hac
    change ((List.finRange n).filter (tripleMask a b c)).length = m
    omega
  refine ⟨fun i => l.get ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i j hij
    have hidx := nodup_get_inj hnd ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    exact Fin.ext (congrArg (fun z : Fin l.length => z.val) hidx)
  · intro i
    have hmem : l.get ⟨i.val, by omega⟩ ∈ l := List.get_mem _ _
    have hm := (List.mem_filter.mp hmem).2
    simp only [tripleMask, Bool.and_eq_true, bne_iff_ne] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩

private theorem deg_induce_eq_triple {n m : Nat} (hnm : m + 3 = n)
    (G : FinGraph n) (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (emb : Fin m → Fin n)
    (hinj : ∀ i j : Fin m, emb i = emb j → i = j)
    (havoid : ∀ i : Fin m, emb i ≠ a ∧ emb i ≠ b ∧ emb i ≠ c)
    (i : Fin m) :
    deg (induce G emb) i = degIn G (tripleMask a b c) (emb i) := by
  have heq := triple_img_eq_mask hnm a b c hab hbc hac emb hinj havoid
  have hs := sumFin_inj_img emb hinj (fun x => if G.adj (emb i) x then 1 else 0)
  have hl : deg (induce G emb) i = sumFin (fun j : Fin m => if G.adj (emb i) (emb j) then 1 else 0) :=
    (sumFin_eq_countFin _).symm
  have hr : sumFin (fun x : Fin n => if inImg emb x then (if G.adj (emb i) x then 1 else 0) else 0) =
      degIn G (tripleMask a b c) (emb i) := by
    unfold degIn; rw [← sumFin_eq_countFin]
    apply sumFin_congr; intro x
    rw [heq x]
    cases tripleMask a b c x <;> cases G.adj (emb i) x <;> simp
  omega

private theorem triple_edge_split_gen {n m : Nat} (hnm : m + 3 = n)
    (G : FinGraph n) (a b c : Fin n) (htrip : IsIndepTriple G a b c)
    (emb : Fin m → Fin n)
    (hinj : ∀ i j : Fin m, emb i = emb j → i = j)
    (havoid : ∀ i : Fin m, emb i ≠ a ∧ emb i ≠ b ∧ emb i ≠ c) :
    edgeCount G = edgeCount (induce G emb) + deg G a + deg G b + deg G c := by
  obtain ⟨hab, hbc, hac, hnab, hnbc, hnac⟩ := htrip
  have heq := triple_img_eq_mask hnm a b c hab hbc hac emb hinj havoid
  have hs_all : sumFin (fun i : Fin m => deg G (emb i)) + deg G a + deg G b + deg G c = edgeCount2 G := by
    have hs1 := sumFin_inj_img emb hinj (fun x => deg G x)
    have hcon : sumFin (fun x : Fin n => if inImg emb x then deg G x else 0) =
        sumFin (fun x : Fin n => if tripleMask a b c x then deg G x else 0) :=
      sumFin_congr (fun x => by rw [heq x])
    have e_c := sumFin_erase_masked (fun x : Fin n => x != a && x != b) (deg G) c
      (by simp [bne_iff_ne.mpr (Ne.symm hac), bne_iff_ne.mpr (Ne.symm hbc)])
    have e_b := sumFin_erase_masked (fun x : Fin n => x != a) (deg G) b
      (by simp [bne_iff_ne.mpr (Ne.symm hab)])
    have e_a := sumFin_erase (deg G) a
    have hm : sumFin (fun x : Fin n => if tripleMask a b c x then deg G x else 0) =
        sumFin (fun x : Fin n => if (x != a && x != b) && (x != c) then deg G x else 0) :=
      sumFin_congr (fun x => by simp [tripleMask])
    change sumFin (fun i : Fin m => deg G (emb i)) = _ at hs1
    have heq2 : edgeCount2 G = sumFin (deg G) := rfl
    rw [heq2, hs1, hcon, hm]; omega
  have hsum_drop : sumFin (fun i : Fin m => deg G (emb i)) =
      edgeCount2 (induce G emb) + deg G a + deg G b + deg G c := by
    have hd : sumFin (fun i : Fin m => deg G (emb i)) =
        sumFin (fun i : Fin m =>
          (deg (induce G emb) i + (if G.adj (emb i) a then 1 else 0)) +
          ((if G.adj (emb i) b then 1 else 0) + (if G.adj (emb i) c then 1 else 0))) := by
      apply sumFin_congr; intro i
      have h1 := degIn_triple_drop G a b c (emb i) hab hbc hac
      have h2 := deg_induce_eq_triple hnm G a b c hab hbc hac emb hinj havoid i
      omega
    rw [hd, sumFin_add, sumFin_add, sumFin_add]
    have hdeg_hit : ∀ w : Fin n, G.adj w a = false → G.adj w b = false → G.adj w c = false →
        sumFin (fun i : Fin m => if G.adj (emb i) w then 1 else 0) = deg G w := by
      intro w ha0 hb0 hc0
      rw [sumFin_inj_img emb hinj (fun x => if G.adj x w then 1 else 0)]
      have hc : sumFin (fun x : Fin n => if inImg emb x then (if G.adj x w then 1 else 0) else 0) =
          sumFin (fun x : Fin n => if G.adj w x then 1 else 0) := by
        apply sumFin_congr; intro x
        rw [heq x, G.symm x w]
        by_cases hxa : x = a
        · subst hxa; simp [tripleMask, ha0]
        · by_cases hxb : x = b
          · subst hxb; simp [tripleMask, hb0]
          · by_cases hxc : x = c
            · subst hxc; simp [tripleMask, hc0]
            · simp [tripleMask, bne_iff_ne.mpr hxa, bne_iff_ne.mpr hxb, bne_iff_ne.mpr hxc]
      rw [hc, sumFin_eq_countFin]; rfl
    have ha_s := hdeg_hit a (G.loopless a) hnab hnac
    have hb_s := hdeg_hit b (by rw [G.symm]; exact hnab) (G.loopless b) hnbc
    have hc_s := hdeg_hit c (by rw [G.symm]; exact hnac) (by rw [G.symm]; exact hnbc) (G.loopless c)
    rw [ha_s, hb_s, hc_s]
    change (sumFin (fun i => deg (induce G emb) i) + deg G a) + (deg G b + deg G c) =
      sumFin (fun i => deg (induce G emb) i) + deg G a + deg G b + deg G c
    omega
  have heG_even := even_edgeCount2 G
  have heH_even := even_edgeCount2 (induce G emb)
  unfold edgeCount
  omega

/-- Minimum degree bound for any `k`-vertex-critical graph (`k ≥ 1`): `∀ u, k - 1 ≤ deg G u`. -/
theorem min_deg_ge_of_vertex_critical {n k : Nat} {G : FinGraph n}
    (hcrit : VertexCritical G k) (_hk : 1 ≤ k) (u : Fin n) :
    k - 1 ≤ deg G u := by
  by_cases hlt : deg G u < k - 1
  · exfalso
    obtain ⟨c, hc⟩ := hcrit.2 u
    have hused_le : countFin (fun col : Fin (k - 1) =>
        (List.finRange n).any (fun v => G.adj u v && (c v == col))) ≤ deg G u := by
      have aux : ∀ l : List (Fin n),
          countFin (fun col : Fin (k - 1) => l.any (fun v => G.adj u v && (c v == col))) ≤
          (l.filter (fun v => G.adj u v)).length := by
        intro l
        induction l with
        | nil =>
          simp only [List.any_nil, List.filter_nil, List.length_nil]
          have hz := countFin_eq_zero_iff.mpr (fun _ : Fin (k - 1) => rfl)
          omega
        | cons x xs ih =>
          cases hx : G.adj u x
          · simp only [List.any_cons, hx, Bool.false_and, Bool.false_or, List.filter_cons,
              Bool.false_eq_true, ↓reduceIte]
            exact ih
          · simp only [List.any_cons, hx, Bool.true_and, List.filter_cons, ↓reduceIte,
              List.length_cons]
            have hstep : countFin (fun col : Fin (k - 1) =>
                (c x == col) || xs.any (fun v => G.adj u v && (c v == col))) ≤
                countFin (fun col : Fin (k - 1) => xs.any (fun v => G.adj u v && (c v == col))) + 1 := by
              have hsp := countFin_split (fun col : Fin (k - 1) => col == c x)
                (fun col => (c x == col) || xs.any (fun v => G.adj u v && (c v == col)))
              have hleft : countFin (fun col : Fin (k - 1) =>
                  (col == c x) && ((c x == col) || xs.any (fun v => G.adj u v && (c v == col)))) ≤ 1 := by
                have := countFin_le_of_imp
                  (fun col : Fin (k - 1) => (col == c x) && ((c x == col) || xs.any (fun v => G.adj u v && (c v == col))))
                  (fun col => col == c x)
                  (fun col h => (Bool.and_eq_true _ _).mp h |>.1)
                rw [countFin_singleton] at this; exact this
              have hright : countFin (fun col : Fin (k - 1) =>
                  !(col == c x) && ((c x == col) || xs.any (fun v => G.adj u v && (c v == col)))) ≤
                  countFin (fun col : Fin (k - 1) => xs.any (fun v => G.adj u v && (c v == col))) := by
                apply countFin_le_of_imp; intro col h
                have ⟨hne, hor⟩ := (Bool.and_eq_true _ _).mp h
                rcases (Bool.or_eq_true _ _).mp hor with heq | hxs
                · exfalso
                  have hcx : col = c x := (beq_iff_eq.mp heq).symm
                  simp [hcx] at hne
                · exact hxs
              omega
            omega
      have hlen : ((List.finRange n).filter (fun v => G.adj u v)).length = deg G u := by
        unfold deg
        exact filter_finRange_len n (fun v => G.adj u v)
      have := aux (List.finRange n)
      omega
    obtain ⟨col0, hcol0⟩ := exists_false_of_countFin_lt
      (fun col : Fin (k - 1) => (List.finRange n).any (fun v => G.adj u v && (c v == col))) (by omega)
    apply hcrit.1
    refine ⟨fun z => if z = u then col0 else c z, ?_⟩
    intro a b hab
    by_cases ha : a = u <;> by_cases hb : b = u
    · subst ha; subst hb; rw [G.loopless] at hab; exact absurd hab (by decide)
    · subst ha; simp only [↓reduceIte, hb]
      intro heq
      have htrue : (G.adj a b && (c b == col0)) = true := by simp [hab, heq.symm]
      have hany : (List.finRange n).any (fun v => G.adj a v && (c v == col0)) = true :=
        List.any_eq_true.mpr ⟨b, List.mem_finRange b, htrue⟩
      rw [hany] at hcol0; exact Bool.false_ne_true hcol0.symm
    · subst hb; simp only [ha, ↓reduceIte]
      intro heq
      have hua : G.adj b a = true := by rw [G.symm]; exact hab
      have htrue : (G.adj b a && (c a == col0)) = true := by simp [hua, heq]
      have hany : (List.finRange n).any (fun v => G.adj b v && (c v == col0)) = true :=
        List.any_eq_true.mpr ⟨a, List.mem_finRange a, htrue⟩
      rw [hany] at hcol0; exact Bool.false_ne_true hcol0.symm
    · simp only [ha, hb, ↓reduceIte]
      exact hc a b (bne_iff_ne.mpr ha) (bne_iff_ne.mpr hb) hab
  · omega

theorem graph_induce_deg_eq {emb : Fin 17 → Fin 20} {v0 v1 v2 : Fin 20}
    (G : FinGraph 20) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb) (i : Fin 17) :
    deg (induce G emb) i = degIn G (tripleMask v0 v1 v2) (emb i) :=
  deg_induce_eq_triple rfl G v0 v1 v2 htrip.1 htrip.2.1 htrip.2.2.1 emb hemb.1 hemb.2 i

theorem graph_triple_edge_split {emb : Fin 17 → Fin 20} {v0 v1 v2 : Fin 20}
    (G : FinGraph 20) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb) :
    edgeCount G = edgeCount (induce G emb) + deg G v0 + deg G v1 + deg G v2 :=
  triple_edge_split_gen rfl G v0 v1 v2 htrip emb hemb.1 hemb.2

theorem graph_triple_edge_split17 {emb : Fin 14 → Fin 17} {w0 w1 w2 : Fin 17}
    (H : FinGraph 17) (htrip : IsIndepTriple H w0 w1 w2)
    (hemb : IsTripleComplement17 w0 w1 w2 emb) :
    edgeCount H = edgeCount (induce H emb) + deg H w0 + deg H w1 + deg H w2 :=
  triple_edge_split_gen rfl H w0 w1 w2 htrip emb hemb.1 hemb.2

theorem graph_H_min_deg_8 {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hE1 : SatisfiesCorE1 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb) (i : Fin 17) :
    8 ≤ deg (induce G emb) i := by
  rw [graph_induce_deg_eq G htrip hemb i]
  have ⟨h0, h1, h2⟩ := hemb.2 i
  exact hE1 v0 v1 v2 htrip (emb i) h0 h1 h2

/-! ## Bucket 1: Graph-Level `C_5`-Homomorphism, `CANON_26`, and `F.2(1)` Bridges -/

theorem coC5Hom_parts_sum_17 (f : Fin 17 → Fin 5) :
    let (n0, n1, n2, n3, n4) := homParts f
    n0 + n1 + n2 + n3 + n4 = 17 := by
  dsimp [homParts, partSize]
  have hc : ∀ v : Fin 17,
      (if f v == ⟨0, by decide⟩ then 1 else 0) +
      (if f v == ⟨1, by decide⟩ then 1 else 0) +
      (if f v == ⟨2, by decide⟩ then 1 else 0) +
      (if f v == ⟨3, by decide⟩ then 1 else 0) +
      (if f v == ⟨4, by decide⟩ then 1 else 0) = 1 := by
    intro v
    have hfv : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 ∨ (f v).val = 3 ∨ (f v).val = 4 := by
      have := (f v).isLt; omega
    rcases hfv with h | h | h | h | h
    · rw [show f v = ⟨0, by decide⟩ from Fin.ext h]; decide
    · rw [show f v = ⟨1, by decide⟩ from Fin.ext h]; decide
    · rw [show f v = ⟨2, by decide⟩ from Fin.ext h]; decide
    · rw [show f v = ⟨3, by decide⟩ from Fin.ext h]; decide
    · rw [show f v = ⟨4, by decide⟩ from Fin.ext h]; decide
  rw [← sumFin_eq_countFin, ← sumFin_eq_countFin, ← sumFin_eq_countFin,
      ← sumFin_eq_countFin, ← sumFin_eq_countFin]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add]
  exact (sumFin_congr hc).trans (sumFin_const 17 1)

private theorem pick_from_countFin_pos {n : Nat} {p : Fin n → Bool} (h : 1 ≤ countFin p) :
    ∃ a : Fin n, p a = true ∧ countFin (fun x => p x && (x != a)) + 1 = countFin p := by
  obtain ⟨a, ha⟩ := exists_of_countFin_pos (by omega : 0 < countFin p)
  exact ⟨a, ha, countFin_erase p a ha⟩

private theorem exists_9_distinct {n : Nat} (p : Fin n → Bool) (h : 9 ≤ countFin p) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin n,
      p a0 = true ∧ p a1 = true ∧ p a2 = true ∧ p a3 = true ∧ p a4 = true ∧
      p a5 = true ∧ p a6 = true ∧ p a7 = true ∧ p a8 = true ∧
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧ a0 ≠ a6 ∧ a0 ≠ a7 ∧ a0 ≠ a8 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧ a1 ≠ a6 ∧ a1 ≠ a7 ∧ a1 ≠ a8 ∧
      a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧ a2 ≠ a6 ∧ a2 ≠ a7 ∧ a2 ≠ a8 ∧
      a3 ≠ a4 ∧ a3 ≠ a5 ∧ a3 ≠ a6 ∧ a3 ≠ a7 ∧ a3 ≠ a8 ∧
      a4 ≠ a5 ∧ a4 ≠ a6 ∧ a4 ≠ a7 ∧ a4 ≠ a8 ∧
      a5 ≠ a6 ∧ a5 ≠ a7 ∧ a5 ≠ a8 ∧
      a6 ≠ a7 ∧ a6 ≠ a8 ∧
      a7 ≠ a8 := by
  obtain ⟨a0, h0, c0⟩ := pick_from_countFin_pos (p := p) (by omega)
  obtain ⟨a1, h1, c1⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0)) (by omega)
  obtain ⟨a2, h2, c2⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0) && (x != a1)) (by omega)
  obtain ⟨a3, h3, c3⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0) && (x != a1) && (x != a2)) (by omega)
  obtain ⟨a4, h4, c4⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0) && (x != a1) && (x != a2) && (x != a3)) (by omega)
  obtain ⟨a5, h5, c5⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0) && (x != a1) && (x != a2) && (x != a3) && (x != a4)) (by omega)
  obtain ⟨a6, h6, c6⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0) && (x != a1) && (x != a2) && (x != a3) && (x != a4) && (x != a5)) (by omega)
  obtain ⟨a7, h7, c7⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0) && (x != a1) && (x != a2) && (x != a3) && (x != a4) && (x != a5) && (x != a6)) (by omega)
  obtain ⟨a8, h8, _⟩ := pick_from_countFin_pos (p := fun x => p x && (x != a0) && (x != a1) && (x != a2) && (x != a3) && (x != a4) && (x != a5) && (x != a6) && (x != a7)) (by omega)
  simp only [Bool.and_eq_true, bne_iff_ne] at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8,
    h0, h1.1, h2.1.1, h3.1.1.1, h4.1.1.1.1, h5.1.1.1.1.1, h6.1.1.1.1.1.1,
    h7.1.1.1.1.1.1.1, h8.1.1.1.1.1.1.1.1,
    h1.2.symm, h2.1.2.symm, h3.1.1.2.symm, h4.1.1.1.2.symm, h5.1.1.1.1.2.symm,
    h6.1.1.1.1.1.2.symm, h7.1.1.1.1.1.1.2.symm, h8.1.1.1.1.1.1.1.2.symm,
    h2.2.symm, h3.1.2.symm, h4.1.1.2.symm, h5.1.1.1.2.symm, h6.1.1.1.1.2.symm,
    h7.1.1.1.1.1.2.symm, h8.1.1.1.1.1.1.2.symm,
    h3.2.symm, h4.1.2.symm, h5.1.1.2.symm, h6.1.1.1.2.symm, h7.1.1.1.1.2.symm,
    h8.1.1.1.1.1.2.symm,
    h4.2.symm, h5.1.2.symm, h6.1.1.2.symm, h7.1.1.1.2.symm, h8.1.1.1.1.2.symm,
    h5.2.symm, h6.1.2.symm, h7.1.1.2.symm, h8.1.1.1.2.symm,
    h6.2.symm, h7.1.2.symm, h8.1.1.2.symm,
    h7.2.symm, h8.1.2.symm,
    h8.2.symm⟩

private theorem c5Adj_nonadj_pair (r : Fin 5) :
    let r2 : Fin 5 := ⟨(r.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
    r ≠ r2 ∧ c5Adj r r = false ∧ c5Adj r2 r2 = false ∧ c5Adj r r2 = false ∧ c5Adj r2 r = false := by
  have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by
    have := r.isLt; omega
  rcases hr with h | h | h | h | h
  · rw [show r = ⟨0, by decide⟩ from Fin.ext h]; decide
  · rw [show r = ⟨1, by decide⟩ from Fin.ext h]; decide
  · rw [show r = ⟨2, by decide⟩ from Fin.ext h]; decide
  · rw [show r = ⟨3, by decide⟩ from Fin.ext h]; decide
  · rw [show r = ⟨4, by decide⟩ from Fin.ext h]; decide

theorem coC5Hom_pair_le_8 {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) (hcf : CliqueFree9 H) (r : Fin 5) :
    partSize f r + partSize f ⟨(r.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ ≤ 8 := by
  let r2 : Fin 5 := ⟨(r.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hne, ha, hb, hab, hba⟩ := c5Adj_nonadj_pair r
  let S : Fin 17 → Bool := fun v => (f v == r) || (f v == r2)
  have hcnt : countFin S = partSize f r + partSize f r2 := by
    unfold partSize
    have hsp := countFin_split (fun v => f v == r) S
    have h1 : countFin (fun v => (f v == r) && S v) = countFin (fun v => f v == r) :=
      countFin_congr (fun v => by dsimp [S]; cases (f v == r) <;> simp)
    have h2 : countFin (fun v => !(f v == r) && S v) = countFin (fun v => f v == r2) := by
      apply countFin_congr; intro v
      cases h1' : (f v == r) <;> cases h2' : (f v == r2) <;> simp [S, h1', h2']
      have := (beq_iff_eq.mp h1').symm.trans (beq_iff_eq.mp h2')
      exact absurd this hne
    omega
  have hadjS : ∀ u v : Fin 17, u ≠ v → S u = true → S v = true → H.adj u v = true := by
    intro u v huv hu hv
    cases h : H.adj u v
    · exfalso
      have hc5 := hhom u v huv h
      rcases (Bool.or_eq_true _ _).mp hu with h1 | h1 <;>
      rcases (Bool.or_eq_true _ _).mp hv with h2 | h2
      · rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, ha] at hc5; exact Bool.false_ne_true hc5
      · rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, hab] at hc5; exact Bool.false_ne_true hc5
      · rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, hba] at hc5; exact Bool.false_ne_true hc5
      · rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, hb] at hc5; exact Bool.false_ne_true hc5
    · rfl
  by_cases hge : 9 ≤ partSize f r + partSize f r2
  · exfalso
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8,
      p0, p1, p2, p3, p4, p5, p6, p7, p8,
      n01, n02, n03, n04, n05, n06, n07, n08,
      n12, n13, n14, n15, n16, n17, n18,
      n23, n24, n25, n26, n27, n28,
      n34, n35, n36, n37, n38,
      n45, n46, n47, n48,
      n56, n57, n58,
      n67, n68, n78⟩ := exists_9_distinct S (by omega)
    exact hcf ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8,
      n01, n02, n03, n04, n05, n06, n07, n08,
      n12, n13, n14, n15, n16, n17, n18,
      n23, n24, n25, n26, n27, n28,
      n34, n35, n36, n37, n38,
      n45, n46, n47, n48,
      n56, n57, n58, n67, n68, n78,
      hadjS _ _ n01 p0 p1, hadjS _ _ n02 p0 p2, hadjS _ _ n03 p0 p3, hadjS _ _ n04 p0 p4,
      hadjS _ _ n05 p0 p5, hadjS _ _ n06 p0 p6, hadjS _ _ n07 p0 p7, hadjS _ _ n08 p0 p8,
      hadjS _ _ n12 p1 p2, hadjS _ _ n13 p1 p3, hadjS _ _ n14 p1 p4, hadjS _ _ n15 p1 p5,
      hadjS _ _ n16 p1 p6, hadjS _ _ n17 p1 p7, hadjS _ _ n18 p1 p8,
      hadjS _ _ n23 p2 p3, hadjS _ _ n24 p2 p4, hadjS _ _ n25 p2 p5, hadjS _ _ n26 p2 p6,
      hadjS _ _ n27 p2 p7, hadjS _ _ n28 p2 p8,
      hadjS _ _ n34 p3 p4, hadjS _ _ n35 p3 p5, hadjS _ _ n36 p3 p6, hadjS _ _ n37 p3 p7,
      hadjS _ _ n38 p3 p8,
      hadjS _ _ n45 p4 p5, hadjS _ _ n46 p4 p6, hadjS _ _ n47 p4 p7, hadjS _ _ n48 p4 p8,
      hadjS _ _ n56 p5 p6, hadjS _ _ n57 p5 p7, hadjS _ _ n58 p5 p8,
      hadjS _ _ n67 p6 p7, hadjS _ _ n68 p6 p8, hadjS _ _ n78 p7 p8⟩
  · exact Nat.le_of_not_lt (fun h => hge (Nat.succ_le_of_lt h))

theorem coC5Hom_canon_mem_26 {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) (hcf : CliqueFree9 H) :
    canon5 (homParts f) ∈ CANON_26 := by
  have hsum := coC5Hom_parts_sum_17 f
  have h02 := coC5Hom_pair_le_8 hhom hcf ⟨0, by decide⟩
  have h13 := coC5Hom_pair_le_8 hhom hcf ⟨1, by decide⟩
  have h24 := coC5Hom_pair_le_8 hhom hcf ⟨2, by decide⟩
  have h30 := coC5Hom_pair_le_8 hhom hcf ⟨3, by decide⟩
  have h41 := coC5Hom_pair_le_8 hhom hcf ⟨4, by decide⟩
  dsimp [homParts] at hsum ⊢
  exact lemma_G2_exact_26_blowups hsum h02 h13 h24 h30 h41

theorem coC5Hom_edge_ge_min {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) :
    136 ≤ edgeCount H + blowupEdgeT (homParts f) := by
  have hrow : ∀ u : Fin 17,
      16 ≤ deg H u +
        partSize f ⟨(f u).val.succ % 5, Nat.mod_lt _ (by decide)⟩ +
        partSize f ⟨((f u).val + 4) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro u
    have hcomp := countFin_complement (fun v => H.adj u v)
    have hself : !(H.adj u u) = true := by simp [H.loopless]
    have her := countFin_erase (fun v => !(H.adj u v)) u hself
    let p1 : Fin 5 := ⟨(f u).val.succ % 5, Nat.mod_lt _ (by decide)⟩
    let p2 : Fin 5 := ⟨((f u).val + 4) % 5, Nat.mod_lt _ (by decide)⟩
    have hle_sum : countFin (fun v => !(H.adj u v) && (v != u)) ≤
        countFin (fun v => (f v == p1) || (f v == p2)) := by
      apply countFin_le_of_imp; intro v hv
      have ⟨hnadj, hne⟩ := (Bool.and_eq_true _ _).mp hv
      have hfalse : H.adj u v = false := by cases h : H.adj u v <;> simp_all
      have hc5 := hhom u v (bne_iff_ne.mp hne).symm hfalse
      have hfu : (f u).val = 0 ∨ (f u).val = 1 ∨ (f u).val = 2 ∨ (f u).val = 3 ∨ (f u).val = 4 := by
        have := (f u).isLt; omega
      have hfv : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 ∨ (f v).val = 3 ∨ (f v).val = 4 := by
        have := (f v).isLt; omega
      rcases hfu with h1 | h1 | h1 | h1 | h1 <;> rcases hfv with h2 | h2 | h2 | h2 | h2 <;>
        (simp only [c5Adj, p1, p2, h1, h2, Nat.succ_eq_add_one, Bool.or_eq_true, beq_iff_eq] at hc5 ⊢;
         first | exact (by decide) | (exfalso; simp only [Fin.ext_iff] at hc5; omega)
               | (left; apply Fin.ext; dsimp; omega) | (right; apply Fin.ext; dsimp; omega))
    have hor_le : countFin (fun v => (f v == p1) || (f v == p2)) ≤ partSize f p1 + partSize f p2 := by
      unfold partSize
      have hsp := countFin_split (fun v => f v == p1) (fun v => (f v == p1) || (f v == p2))
      have h1 : countFin (fun v => (f v == p1) && ((f v == p1) || (f v == p2))) =
          countFin (fun v => f v == p1) := countFin_congr (fun v => by cases (f v == p1) <;> simp)
      have h2 : countFin (fun v => !(f v == p1) && ((f v == p1) || (f v == p2))) ≤
          countFin (fun v => f v == p2) :=
        countFin_le_of_imp _ _ (fun v h => by
          cases h1' : (f v == p1) <;> cases h2' : (f v == p2) <;> simp [h1', h2'] at h ⊢)
      omega
    have hcomp' : deg H u + countFin (fun v => !(H.adj u v)) = 17 := hcomp
    have hself' : countFin (fun v => !(H.adj u v) && (v != u)) + 1 = countFin (fun v => !(H.adj u v)) := her
    have hle' : countFin (fun v => !(H.adj u v) && (v != u)) ≤ partSize f p1 + partSize f p2 :=
      Nat.le_trans hle_sum hor_le
    change 16 ≤ deg H u + partSize f p1 + partSize f p2
    omega
  have hsum := sumFin_le_of_le hrow
  rw [sumFin_const, sumFin_add, sumFin_add] at hsum
  have hpart_sum :
      sumFin (fun u : Fin 17 => partSize f ⟨(f u).val.succ % 5, Nat.mod_lt _ (by decide)⟩) +
      sumFin (fun u : Fin 17 => partSize f ⟨((f u).val + 4) % 5, Nat.mod_lt _ (by decide)⟩) =
      2 * blowupEdgeT (homParts f) := by
    have hstep : ∀ g : Fin 5 → Nat,
        sumFin (fun u : Fin 17 => g (f u)) =
        partSize f ⟨0, by decide⟩ * g ⟨0, by decide⟩ +
        partSize f ⟨1, by decide⟩ * g ⟨1, by decide⟩ +
        partSize f ⟨2, by decide⟩ * g ⟨2, by decide⟩ +
        partSize f ⟨3, by decide⟩ * g ⟨3, by decide⟩ +
        partSize f ⟨4, by decide⟩ * g ⟨4, by decide⟩ := by
      intro g
      have hmul : ∀ (r : Fin 5),
          sumFin (fun u : Fin 17 => if f u == r then g r else 0) = partSize f r * g r := by
        intro r
        have aux : ∀ k (p : Fin k → Bool) (c : Nat),
            sumFin (fun i : Fin k => if p i then c else 0) = countFin p * c := by
          intro k; induction k with
          | zero => intro _ _; simp [sumFin, countFin]
          | succ k ih =>
            intro p c
            simp only [sumFin, countFin, ih]
            cases p ⟨0, Nat.zero_lt_succ k⟩ <;> simp [Nat.add_mul] <;> omega
        exact aux 17 (fun u => f u == r) (g r)
      rw [← hmul ⟨0, by decide⟩, ← hmul ⟨1, by decide⟩, ← hmul ⟨2, by decide⟩,
          ← hmul ⟨3, by decide⟩, ← hmul ⟨4, by decide⟩]
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro u
      have hfv : (f u).val = 0 ∨ (f u).val = 1 ∨ (f u).val = 2 ∨ (f u).val = 3 ∨ (f u).val = 4 := by
        have := (f u).isLt; omega
      rcases hfv with h | h | h | h | h
      · rw [show f u = ⟨0, by decide⟩ from Fin.ext h]; simp
      · rw [show f u = ⟨1, by decide⟩ from Fin.ext h]; simp
      · rw [show f u = ⟨2, by decide⟩ from Fin.ext h]; simp
      · rw [show f u = ⟨3, by decide⟩ from Fin.ext h]; simp
      · rw [show f u = ⟨4, by decide⟩ from Fin.ext h]; simp
    rw [hstep (fun r => partSize f ⟨r.val.succ % 5, Nat.mod_lt _ (by decide)⟩),
        hstep (fun r => partSize f ⟨(r.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)]
    dsimp [homParts, blowupEdgeT]
    change
      partSize f ⟨0, by decide⟩ * partSize f ⟨1, by decide⟩ +
      partSize f ⟨1, by decide⟩ * partSize f ⟨2, by decide⟩ +
      partSize f ⟨2, by decide⟩ * partSize f ⟨3, by decide⟩ +
      partSize f ⟨3, by decide⟩ * partSize f ⟨4, by decide⟩ +
      partSize f ⟨4, by decide⟩ * partSize f ⟨0, by decide⟩ +
      (partSize f ⟨0, by decide⟩ * partSize f ⟨4, by decide⟩ +
       partSize f ⟨1, by decide⟩ * partSize f ⟨0, by decide⟩ +
       partSize f ⟨2, by decide⟩ * partSize f ⟨1, by decide⟩ +
       partSize f ⟨3, by decide⟩ * partSize f ⟨2, by decide⟩ +
       partSize f ⟨4, by decide⟩ * partSize f ⟨3, by decide⟩) =
      2 * (partSize f ⟨0, by decide⟩ * partSize f ⟨1, by decide⟩ +
           partSize f ⟨1, by decide⟩ * partSize f ⟨2, by decide⟩ +
           partSize f ⟨2, by decide⟩ * partSize f ⟨3, by decide⟩ +
           partSize f ⟨3, by decide⟩ * partSize f ⟨4, by decide⟩ +
           partSize f ⟨4, by decide⟩ * partSize f ⟨0, by decide⟩)
    rw [Nat.mul_comm (partSize f ⟨1, by decide⟩) (partSize f ⟨0, by decide⟩),
        Nat.mul_comm (partSize f ⟨2, by decide⟩) (partSize f ⟨1, by decide⟩),
        Nat.mul_comm (partSize f ⟨3, by decide⟩) (partSize f ⟨2, by decide⟩),
        Nat.mul_comm (partSize f ⟨4, by decide⟩) (partSize f ⟨3, by decide⟩),
        Nat.mul_comm (partSize f ⟨0, by decide⟩) (partSize f ⟨4, by decide⟩)]
    omega
  have hev := even_edgeCount2 H
  have hsum' : 272 ≤ edgeCount2 H + 2 * blowupEdgeT (homParts f) := by
    have h272 : sumFin (fun _ : Fin 17 => 16) = 272 := by decide
    have hsum2 : 272 ≤ sumFin (deg H) +
        (sumFin (fun u : Fin 17 => partSize f ⟨(f u).val.succ % 5, Nat.mod_lt _ (by decide)⟩) +
         sumFin (fun u : Fin 17 => partSize f ⟨((f u).val + 4) % 5, Nat.mod_lt _ (by decide)⟩)) := by
      rw [← h272]; omega
    rw [hpart_sum] at hsum2; exact hsum2
  unfold edgeCount
  omega

private theorem blowupEdgeT_ge_57_of_mem_26_ne :
    (CANON_26.all fun t =>
      (t == canon5 (1, 4, 4, 4, 4)) || (t == canon5 (2, 4, 3, 4, 4)) || (57 ≤ blowupEdgeT t)) = true := by
  decide

private theorem blowupEdgeT_canon5 (t : Nat × Nat × Nat × Nat × Nat) :
    blowupEdgeT (canon5 t) = blowupEdgeT t := by
  obtain ⟨a, b, c, d, e⟩ := t
  have h1 : ∀ x y : Nat × Nat × Nat × Nat × Nat,
      blowupEdgeT (tupleMin x y) = blowupEdgeT x ∨ blowupEdgeT (tupleMin x y) = blowupEdgeT y := by
    intro x y; unfold tupleMin; by_cases h : tupleLt x y = true <;> simp [h]
  have hr1 : blowupEdgeT (b, c, d, e, a) = blowupEdgeT (a, b, c, d, e) := by dsimp [blowupEdgeT]; omega
  have hr2 : blowupEdgeT (c, d, e, a, b) = blowupEdgeT (a, b, c, d, e) := by dsimp [blowupEdgeT]; omega
  have hr3 : blowupEdgeT (d, e, a, b, c) = blowupEdgeT (a, b, c, d, e) := by dsimp [blowupEdgeT]; omega
  have hr4 : blowupEdgeT (e, a, b, c, d) = blowupEdgeT (a, b, c, d, e) := by dsimp [blowupEdgeT]; omega
  have hf0 : blowupEdgeT (e, d, c, b, a) = blowupEdgeT (a, b, c, d, e) := by
    dsimp [blowupEdgeT]; simp only [Nat.mul_comm]; omega
  have hf1 : blowupEdgeT (d, c, b, a, e) = blowupEdgeT (a, b, c, d, e) := by
    dsimp [blowupEdgeT]; simp only [Nat.mul_comm]; omega
  have hf2 : blowupEdgeT (c, b, a, e, d) = blowupEdgeT (a, b, c, d, e) := by
    dsimp [blowupEdgeT]; simp only [Nat.mul_comm]; omega
  have hf3 : blowupEdgeT (b, a, e, d, c) = blowupEdgeT (a, b, c, d, e) := by
    dsimp [blowupEdgeT]; simp only [Nat.mul_comm]; omega
  have hf4 : blowupEdgeT (a, e, d, c, b) = blowupEdgeT (a, b, c, d, e) := by
    dsimp [blowupEdgeT]; simp only [Nat.mul_comm]; omega
  unfold canon5
  have hmin : ∀ x y : Nat × Nat × Nat × Nat × Nat,
      blowupEdgeT x = blowupEdgeT (a, b, c, d, e) →
      blowupEdgeT y = blowupEdgeT (a, b, c, d, e) →
      blowupEdgeT (tupleMin x y) = blowupEdgeT (a, b, c, d, e) := by
    intro x y hx hy
    rcases h1 x y with h | h <;> rw [h] <;> assumption
  exact hmin _ _ rfl (hmin _ _ hr1 (hmin _ _ hr2 (hmin _ _ hr3 (hmin _ _ hr4
    (hmin _ _ hf0 (hmin _ _ hf1 (hmin _ _ hf2 (hmin _ _ hf3 hf4))))))))

theorem bucket1_e79_eliminates_two_blowups {H : FinGraph 17} {f : Fin 17 → Fin 5}
    (hhom : IsCoC5Hom H f) (hcf : CliqueFree9 H) (heH : edgeCount H ≤ 79) :
    canon5 (homParts f) ≠ canon5 (1, 4, 4, 4, 4) ∧
    canon5 (homParts f) ≠ canon5 (2, 4, 3, 4, 4) := by
  have hmem := coC5Hom_canon_mem_26 hhom hcf
  have hge := coC5Hom_edge_ge_min hhom
  have heq := blowupEdgeT_canon5 (homParts f)
  have hall := List.all_eq_true.mp blowupEdgeT_ge_57_of_mem_26_ne (canon5 (homParts f)) hmem
  have hle : blowupEdgeT (canon5 (homParts f)) ≥ 57 := by
    rw [heq]; omega
  have hpair : ∀ (a : Nat × Nat × Nat × Nat × Nat),
      canon5 (homParts f) = canon5 a → blowupEdgeT (canon5 a) = 56 → False := by
    intro a h1 h2; rw [h1, h2] at hle; omega
  exact ⟨fun h => hpair (1, 4, 4, 4, 4) h (by decide),
         fun h => hpair (2, 4, 3, 4, 4) h (by decide)⟩

theorem bucket1_deg8_forbids_adj_Ubc {G : FinGraph 20} {v0 v1 v2 : Fin 20}
    {emb : Fin 17 → Fin 20}
    (hE1 : SatisfiesCorE1 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    {u x : Fin 17} (hdeg : deg (induce G emb) u = 8)
    (hu0 : G.adj (emb u) v0 = false)
    (hx1 : G.adj v1 (emb x) = false) (hx2 : G.adj v2 (emb x) = false) :
    (induce G emb).adj u x = false := by
  cases h : (induce G emb).adj u x
  · rfl
  · exfalso
    have hdegH : degIn G (tripleMask v0 v1 v2) (emb u) = 8 := by
      rw [← graph_induce_deg_eq G htrip hemb u]; exact hdeg
    have ⟨_, hu1, hu2⟩ := hemb.2 u
    have ⟨_, hx1_ne, hx2_ne⟩ := hemb.2 x
    exact corollary_F2_type1 hE1 htrip h hdegH hu0 hx1 hx2
      (Ne.symm hx1_ne) (Ne.symm hx2_ne) hu1 hu2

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
  intro x
  cases hx1 : G.adj v1 (emb x)
  · cases hx2 : G.adj v2 (emb x)
    · exfalso
      have hn1 := bucket1_deg8_forbids_adj_Ubc hE1 htrip hemb hd1 hu1 hx1 hx2
      have hn2 := bucket1_deg8_forbids_adj_Ubc hE1 htrip hemb hd2 hu2 hx1 hx2
      have hx0 : G.adj v0 (emb x) = true := by
        cases h0 : G.adj v0 (emb x)
        · exfalso
          have ⟨hxv0, hxv1, hxv2⟩ := hemb.2 x
          rcases hind v0 v1 v2 (emb x) htrip.1 htrip.2.2.1 hxv0.symm htrip.2.1 hxv1.symm hxv2.symm with
            h | h | h | h | h | h
          · rw [htrip.2.2.2.1] at h; exact Bool.false_ne_true h
          · rw [htrip.2.2.2.2.2] at h; exact Bool.false_ne_true h
          · rw [h0] at h; exact Bool.false_ne_true h
          · rw [htrip.2.2.2.2.1] at h; exact Bool.false_ne_true h
          · rw [hx1] at h; exact Bool.false_ne_true h
          · rw [hx2] at h; exact Bool.false_ne_true h
        · rfl
      have hne1 : u1 ≠ x := fun h => by subst h; rw [G.symm, hx0] at hu1; exact Bool.false_ne_true hu1.symm
      have hne2 : u2 ≠ x := fun h => by subst h; rw [G.symm, hx0] at hu2; exact Bool.false_ne_true hu2.symm
      have hc1 : c5Adj r (f x) = true := by rw [← hr1]; exact (hbl u1 x hne1).mp hn1
      have hc2 : c5Adj ⟨(r.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ (f x) = true := by
        rw [← hr2]; exact (hbl u2 x hne2).mp hn2
      have hr_c : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by
        have := r.isLt; omega
      have hx_c : (f x).val = 0 ∨ (f x).val = 1 ∨ (f x).val = 2 ∨ (f x).val = 3 ∨ (f x).val = 4 := by
        have := (f x).isLt; omega
      rcases hr_c with h1 | h1 | h1 | h1 | h1 <;> rcases hx_c with h2 | h2 | h2 | h2 | h2 <;>
        simp [c5Adj, h1, h2] at hc1 hc2
    · exact Or.inr rfl
  · exact Or.inl rfl

theorem bucket1_U_inter_sum_ge_5 {G : FinGraph 20} {v0 v1 v2 : Fin 20}
    {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (hsumw : deg G v0 + deg G v1 + deg G v2 ≤ 29) :
    5 ≤ countFin (fun i : Fin 17 => !(G.adj v0 (emb i)) && !(G.adj v1 (emb i)))
      + countFin (fun i : Fin 17 => !(G.adj v0 (emb i)) && !(G.adj v2 (emb i)))
      + countFin (fun i : Fin 17 => !(G.adj v1 (emb i)) && !(G.adj v2 (emb i))) := by
  have hhit : ∀ i : Fin 17,
      (if !(G.adj v0 (emb i)) then 1 else 0) +
      (if !(G.adj v1 (emb i)) then 1 else 0) +
      (if !(G.adj v2 (emb i)) then 1 else 0) ≤
      1 +
      ((if !(G.adj v0 (emb i)) && !(G.adj v1 (emb i)) then 1 else 0) +
       (if !(G.adj v0 (emb i)) && !(G.adj v2 (emb i)) then 1 else 0) +
       (if !(G.adj v1 (emb i)) && !(G.adj v2 (emb i)) then 1 else 0)) := by
    intro i
    have ⟨h0, h1, h2⟩ := hemb.2 i
    cases a0 : G.adj v0 (emb i) <;> cases a1 : G.adj v1 (emb i) <;> cases a2 : G.adj v2 (emb i)
    · exfalso
      rcases hind v0 v1 v2 (emb i) htrip.1 htrip.2.2.1 h0.symm htrip.2.1 h1.symm h2.symm with
        h | h | h | h | h | h
      · rw [htrip.2.2.2.1] at h; exact Bool.false_ne_true h
      · rw [htrip.2.2.2.2.2] at h; exact Bool.false_ne_true h
      · rw [a0] at h; exact Bool.false_ne_true h
      · rw [htrip.2.2.2.2.1] at h; exact Bool.false_ne_true h
      · rw [a1] at h; exact Bool.false_ne_true h
      · rw [a2] at h; exact Bool.false_ne_true h
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  have hs := sumFin_le_of_le hhit
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add, sumFin_add, sumFin_const] at hs
  rw [sumFin_eq_countFin, sumFin_eq_countFin, sumFin_eq_countFin,
      sumFin_eq_countFin, sumFin_eq_countFin, sumFin_eq_countFin] at hs
  have hU_eq : ∀ w : Fin 20, G.adj w v0 = false → G.adj w v1 = false → G.adj w v2 = false →
      countFin (fun i : Fin 17 => !(G.adj w (emb i))) + deg G w = 17 := by
    intro w ha0 hb0 hc0
    have hcomp := countFin_complement (fun i : Fin 17 => G.adj w (emb i))
    have hdeg_eq : countFin (fun i : Fin 17 => G.adj w (emb i)) = deg G w := by
      have hi := sumFin_inj_img emb hemb.1 (fun x => if G.adj w x then 1 else 0)
      have heq := triple_img_eq_mask rfl v0 v1 v2 htrip.1 htrip.2.1 htrip.2.2.1 emb hemb.1 hemb.2
      rw [← sumFin_eq_countFin, hi]
      have hcon : sumFin (fun x : Fin 20 => if inImg emb x then (if G.adj w x then 1 else 0) else 0) =
          sumFin (fun x : Fin 20 => if G.adj w x then 1 else 0) := by
        apply sumFin_congr; intro x
        rw [heq x]
        by_cases hxa : x = v0
        · subst hxa; simp [tripleMask, ha0]
        · by_cases hxb : x = v1
          · subst hxb; simp [tripleMask, hb0]
          · by_cases hxc : x = v2
            · subst hxc; simp [tripleMask, hc0]
            · simp [tripleMask, bne_iff_ne.mpr hxa, bne_iff_ne.mpr hxb, bne_iff_ne.mpr hxc]
      rw [hcon, sumFin_eq_countFin]; rfl
    omega
  have u0 := hU_eq v0 (G.loopless v0) htrip.2.2.2.1 htrip.2.2.2.2.2
  have u1 := hU_eq v1 (by rw [G.symm]; exact htrip.2.2.2.1) (G.loopless v1) htrip.2.2.2.2.1
  have u2 := hU_eq v2 (by rw [G.symm]; exact htrip.2.2.2.2.2) (by rw [G.symm]; exact htrip.2.2.2.2.1) (G.loopless v2)
  omega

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
  have hd0 : 9 ≤ deg G v0 := min_deg_ge_of_vertex_critical hcrit (by decide) v0
  have hd1 : 9 ≤ deg G v1 := min_deg_ge_of_vertex_critical hcrit (by decide) v1
  have hd2 : 9 ≤ deg G v2 := min_deg_ge_of_vertex_critical hcrit (by decide) v2
  have hsplit := graph_triple_edge_split G htrip hemb
  have hbud : edgeCount (induce G emb) + deg G v0 + deg G v1 + deg G v2 ≤ 108 := by omega
  have hrange := edge_range_71_to_81 hky hd0 hd1 hd2 hbud
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact hPillar2 hlo hhi
  · by_cases hex : ∃ f : Fin 17 → Fin 5, IsCoC5Hom (induce G emb) f
    · obtain ⟨f, hf⟩ := hex
      have h26 := coC5Hom_canon_mem_26 hf hcf
      have hminE := coC5Hom_edge_ge_min hf
      have hs3 : ∀ a b c : Nat, 9 ≤ a → 9 ≤ b → 9 ≤ c →
          9 ≤ (sort3 a b c).1 ∧ (sort3 a b c).1 ≤ (sort3 a b c).2.1 ∧
          (sort3 a b c).2.1 ≤ (sort3 a b c).2.2 ∧
          (sort3 a b c).1 + (sort3 a b c).2.1 + (sort3 a b c).2.2 = a + b + c := by
        intro a b c ha hb hc; dsimp [sort3]
        by_cases hbc : b ≤ c <;> by_cases hab : a ≤ b <;> by_cases hac : a ≤ c <;>
          simp only [Nat.min_def, Nat.max_def, hbc, hab, hac, ↓reduceIte] <;> omega
      have hsp3 := hs3 (deg G v0) (deg G v1) (deg G v2) hd0 hd1 hd2
      have hw := lemma_G2_exhaustive_4_w_regimes
        (w0 := (sort3 (deg G v0) (deg G v1) (deg G v2)).1)
        (w1 := (sort3 (deg G v0) (deg G v1) (deg G v2)).2.1)
        (w2 := (sort3 (deg G v0) (deg G v1) (deg G v2)).2.2)
        (eH := edgeCount (induce G emb))
        hsp3.1 hsp3.2.1 hsp3.2.2.1 hlo hhi (by omega)
      have hreg : (let (w0, w1, w2) := sort3 (deg G v0) (deg G v1) (deg G v2)
          let eH := edgeCount (induce G emb)
          (w0 = 9 ∧ w1 = 9 ∧ w2 = 9 ∧ eH ≤ 81) ∨
          (w0 = 9 ∧ w1 = 9 ∧ w2 = 10 ∧ eH ≤ 80) ∨
          (w0 = 9 ∧ w1 = 9 ∧ w2 = 11 ∧ eH ≤ 79 ∧
            canon5 (homParts f) ≠ canon5 (1, 4, 4, 4, 4) ∧
            canon5 (homParts f) ≠ canon5 (2, 4, 3, 4, 4)) ∨
          (w0 = 9 ∧ w1 = 10 ∧ w2 = 10 ∧ eH ≤ 79 ∧
            canon5 (homParts f) ≠ canon5 (1, 4, 4, 4, 4) ∧
            canon5 (homParts f) ≠ canon5 (2, 4, 3, 4, 4))) := by
        dsimp [sort3] at hw ⊢
        rcases hw with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have he := bucket1_e79_eliminates_two_blowups hf hcf h.2.2.2
          exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, he.1, he.2⟩))
        · have he := bucket1_e79_eliminates_two_blowups hf hcf h.2.2.2
          exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, he.1, he.2⟩))
      have hinter := bucket1_U_inter_sum_ge_5 hind htrip hemb (by omega)
      have hdeg8 := fun u x hdu hu0 hx1 hx2 =>
        bucket1_deg8_forbids_adj_Ubc hE1 htrip hemb (u := u) (x := x) hdu hu0 hx1 hx2
      exact hPillar1 f hf h26 hminE hreg hinter hdeg8
    · exact hPillar3 hex hlo hhi

/-! ## Bucket 2: End-to-End Graph-Level Eliminations (`e = 79` and `e = 80`) -/

private theorem deg_ge_H_plus_1_of_indep3 {G : FinGraph 20} {v0 v1 v2 : Fin 20}
    {emb : Fin 17 → Fin 20} (hind : IndepAtMost3 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb) (i : Fin 17) :
    deg (induce G emb) i + 1 ≤ deg G (emb i) := by
  have hd := degIn_triple_drop G v0 v1 v2 (emb i) htrip.1 htrip.2.1 htrip.2.2.1
  have heq := graph_induce_deg_eq G htrip hemb i
  have ⟨h0, h1, h2⟩ := hemb.2 i
  cases a0 : G.adj (emb i) v0 <;> cases a1 : G.adj (emb i) v1 <;> cases a2 : G.adj (emb i) v2
  · exfalso
    rcases hind v0 v1 v2 (emb i) htrip.1 htrip.2.2.1 h0.symm htrip.2.1 h1.symm h2.symm with
      h | h | h | h | h | h
    · rw [htrip.2.2.2.1] at h; exact Bool.false_ne_true h
    · rw [htrip.2.2.2.2.2] at h; exact Bool.false_ne_true h
    · rw [G.symm, a0] at h; exact Bool.false_ne_true h
    · rw [htrip.2.2.2.2.1] at h; exact Bool.false_ne_true h
    · rw [G.symm, a1] at h; exact Bool.false_ne_true h
    · rw [G.symm, a2] at h; exact Bool.false_ne_true h
  · simp [a0, a1, a2] at hd; omega
  · simp [a0, a1, a2] at hd; omega
  · simp [a0, a1, a2] at hd; omega
  · simp [a0, a1, a2] at hd; omega
  · simp [a0, a1, a2] at hd; omega
  · simp [a0, a1, a2] at hd; omega
  · simp [a0, a1, a2] at hd; omega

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
  have hab : emb a ≠ emb b := fun h => htripH.1 (hemb.1 a b h)
  have hbc : emb b ≠ emb c := fun h => htripH.2.1 (hemb.1 b c h)
  have hac : emb a ≠ emb c := fun h => htripH.2.2.1 (hemb.1 a c h)
  have htripG : IsIndepTriple G (emb a) (emb b) (emb c) :=
    ⟨hab, hbc, hac, htripH.2.2.2.1, htripH.2.2.2.2.1, htripH.2.2.2.2.2⟩
  obtain ⟨emb', hinj', havoid'⟩ := exists_triple_complement rfl (emb a) (emb b) (emb c) hab hbc hac
  have hemb' : IsTripleComplement (emb a) (emb b) (emb c) emb' := ⟨hinj', havoid'⟩
  have hsplit := graph_triple_edge_split G htripG hemb'
  have hrem := he0 (emb a) (emb b) (emb c) htripG emb' hemb'
  have ha := deg_ge_H_plus_1_of_indep3 hind htrip hemb a
  have hb := deg_ge_H_plus_1_of_indep3 hind htrip hemb b
  have hc := deg_ge_H_plus_1_of_indep3 hind htrip hemb c
  exact cascading_triple_deg_sum_bound heG hrem hsplit ha hb hc

theorem extraEdgeLB14_sound {r : Nat} (M : FinGraph 14)
    (hmin : ∀ v : Fin 14, 5 ≤ deg M v)
    (embC : Fin r → Fin 14) (hinj : ∀ i j : Fin r, embC i = embC j → i = j)
    (hr_lo : 8 ≤ r) (hr_hi : r ≤ 14) :
    edgeCount (induce M embC) + extraEdgeLB14 r ≤ edgeCount M := by
  let inC : Fin 14 → Bool := inImg embC
  let inT : Fin 14 → Bool := fun x => !(inC x)
  have hcntC : countFin inC = r := countFin_inImg_eq embC hinj
  have hcntT : countFin inT = 14 - r := by
    have hcomp := countFin_complement inC
    change countFin inC + countFin inT = 14 at hcomp; omega
  have heC2 : edgeCount2 (induce M embC) = sumFin (fun u : Fin 14 => if inC u then degIn M inC u else 0) := by
    unfold edgeCount2
    rw [← sumFin_inj_img embC hinj (fun u => degIn M inC u)]
    apply sumFin_congr; intro i
    unfold deg degIn
    rw [← sumFin_eq_countFin, show sumFin (fun j : Fin r => if (induce M embC).adj i j then 1 else 0) =
        sumFin (fun j : Fin r => (fun v => if M.adj (embC i) v then 1 else 0) (embC j)) from rfl,
        sumFin_inj_img embC hinj (fun v => if M.adj (embC i) v then 1 else 0),
        ← sumFin_eq_countFin]
    apply sumFin_congr; intro v
    change (if inImg embC v then (if M.adj (embC i) v then 1 else 0) else 0) =
      if inImg embC v && M.adj (embC i) v then 1 else 0
    cases inImg embC v <;> cases M.adj (embC i) v <;> simp
  have hsplit_u : ∀ u : Fin 14, degIn M inC u + degIn M inT u = deg M u := by
    intro u; unfold degIn deg
    have := countFin_split inC (fun v => M.adj u v)
    have h1 : countFin (fun v => inC v && M.adj u v) = degIn M inC u := rfl
    have h2 : countFin (fun v => !(inC v) && M.adj u v) = degIn M inT u := rfl
    omega
  have hM2 : edgeCount2 M =
      sumFin (fun u : Fin 14 => if inC u then degIn M inC u else 0) +
      sumFin (fun u : Fin 14 => if inC u then degIn M inT u else 0) +
      sumFin (fun u : Fin 14 => if inT u then degIn M inC u else 0) +
      sumFin (fun u : Fin 14 => if inT u then degIn M inT u else 0) := by
    unfold edgeCount2
    have hsp := sumFin_split inC (deg M)
    have hsc : sumFin (fun u : Fin 14 => if inC u then deg M u else 0) =
        sumFin (fun u : Fin 14 => if inC u then degIn M inC u else 0) +
        sumFin (fun u : Fin 14 => if inC u then degIn M inT u else 0) := by
      rw [← sumFin_add]; apply sumFin_congr; intro u
      cases inC u <;> simp [hsplit_u u]
    have hst : sumFin (fun u : Fin 14 => if inT u then deg M u else 0) =
        sumFin (fun u : Fin 14 => if inT u then degIn M inC u else 0) +
        sumFin (fun u : Fin 14 => if inT u then degIn M inT u else 0) := by
      rw [← sumFin_add]; apply sumFin_congr; intro u
      cases inT u <;> simp [hsplit_u u]
    change sumFin (fun u : Fin 14 => if inC u then deg M u else 0) +
           sumFin (fun u : Fin 14 => if inT u then deg M u else 0) = sumFin (deg M) at hsp
    rw [hsc, hst] at hsp
    change sumFin (deg M) = _
    omega
  have hsym_CT := degIn_symm_sum M inC inT
  have hT_deg_ge : 5 * (14 - r) ≤
      sumFin (fun u : Fin 14 => if inT u then degIn M inC u else 0) +
      sumFin (fun u : Fin 14 => if inT u then degIn M inT u else 0) := by
    have hrow : ∀ u : Fin 14, (if inT u then 5 else 0) ≤ (if inT u then deg M u else 0) := by
      intro u; cases inT u <;> simp [hmin u]
    have hs := sumFin_le_of_le hrow
    have hl : sumFin (fun u : Fin 14 => if inT u then 5 else 0) = countFin inT * 5 := by
      have aux : ∀ k (p : Fin k → Bool), sumFin (fun i : Fin k => if p i then 5 else 0) = countFin p * 5 := by
        intro k; induction k with
        | zero => intro _; simp [sumFin, countFin]
        | succ k ih => intro p; simp only [sumFin, countFin, ih]; cases p ⟨0, Nat.zero_lt_succ k⟩ <;> simp [Nat.add_mul] <;> omega
      exact aux 14 inT
    have hst : sumFin (fun u : Fin 14 => if inT u then deg M u else 0) =
        sumFin (fun u : Fin 14 => if inT u then degIn M inC u else 0) +
        sumFin (fun u : Fin 14 => if inT u then degIn M inT u else 0) := by
      rw [← sumFin_add]; apply sumFin_congr; intro u
      cases inT u <;> simp [hsplit_u u]
    rw [hl, hcntT, hst] at hs; rw [Nat.mul_comm] at hs; exact hs
  have hT_deg_le : sumFin (fun u : Fin 14 => if inT u then degIn M inT u else 0) ≤
      (14 - r) * (14 - r - 1) := by
    have hrow : ∀ u : Fin 14,
        (if inT u then degIn M inT u else 0) ≤ (if inT u then 14 - r - 1 else 0) := by
      intro u; cases hu : inT u
      · simp
      · simp only [↓reduceIte]
        have hle := countFin_le_of_imp (fun v => inT v && M.adj u v) (fun v => inT v && (v != u))
          (fun v hv => by
            have ⟨hvt, hadj⟩ := (Bool.and_eq_true _ _).mp hv
            have hne : v ≠ u := fun h => by subst h; rw [M.loopless] at hadj; exact Bool.false_ne_true hadj
            simp [hvt, bne_iff_ne.mpr hne])
        have her := countFin_erase inT u hu
        unfold degIn; omega
    have hs := sumFin_le_of_le hrow
    have hr : sumFin (fun u : Fin 14 => if inT u then 14 - r - 1 else 0) = countFin inT * (14 - r - 1) := by
      have aux : ∀ k (p : Fin k → Bool) (c : Nat),
          sumFin (fun i : Fin k => if p i then c else 0) = countFin p * c := by
        intro k; induction k with
        | zero => intro _ _; simp [sumFin, countFin]
        | succ k ih => intro p c; simp only [sumFin, countFin, ih]; cases p ⟨0, Nat.zero_lt_succ k⟩ <;> simp [Nat.add_mul] <;> omega
      exact aux 14 inT (14 - r - 1)
    have hconst : sumFin (fun u : Fin 14 => if inT u then 14 - r - 1 else 0) = (14 - r) * (14 - r - 1) := by
      rw [hr, hcntT]
    omega
  have hevM := even_edgeCount2 M
  have hevC := even_edgeCount2 (induce M embC)
  have hevT := even_sumFin_masked_adj M inT
  have h14_cases : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases h14_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (change edgeCount2 (induce M embC) / 2 + extraEdgeLB14 _ ≤ edgeCount2 M / 2;
     dsimp [extraEdgeLB14]; omega)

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
  let M := induce H embM
  have hminM : ∀ v : Fin 14, 5 ≤ deg M v := fun v => by
    have hd := degIn_triple_drop H w0 w1 w2 (embM v) htrip.1 htrip.2.1 htrip.2.2.1
    have heq := deg_induce_eq_triple rfl H w0 w1 w2 htrip.1 htrip.2.1 htrip.2.2.1 embM hembM.1 hembM.2 v
    have h0 : (if H.adj (embM v) w0 then 1 else 0) ≤ 1 := by cases H.adj (embM v) w0 <;> decide
    have h1 : (if H.adj (embM v) w1 then 1 else 0) ≤ 1 := by cases H.adj (embM v) w1 <;> decide
    have h2 : (if H.adj (embM v) w2 then 1 else 0) ≤ 1 := by cases H.adj (embM v) w2 <;> decide
    have hminv := hminH (embM v); have hdrop' : deg M v + (if H.adj (embM v) w0 then 1 else 0) + (if H.adj (embM v) w1 then 1 else 0) + (if H.adj (embM v) w2 then 1 else 0) = deg H (embM v) := by rw [heq]; exact hd
    omega
  have hsp := graph_triple_edge_split17 H htrip hembM
  have hw0 := hminH w0; have hw1 := hminH w1; have hw2 := hminH w2
  have heM : edgeCount M ≤ 56 := by
    change edgeCount H = edgeCount M + deg H w0 + deg H w1 + deg H w2 at hsp
    change edgeCount H ≤ 80 at heH
    omega
  have hlb := extraEdgeLB14_sound M hminM embC hinj hr_lo hr_hi
  obtain ⟨eC, heC, hce⟩ := hGallai (induce M embC) hcritC
  exact lemma_H2_gallai_peel_survivors hr_lo hr_hi heC (by omega)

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
  let H := induce G emb
  let M := induce H embM
  have hminH : ∀ v : Fin 17, 8 ≤ deg H v := fun v => graph_H_min_deg_8 hE1 htrip hemb v
  have hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 26 := fun a b c hab hac hbc h1 h2 h3 => by
    have hcb := graph_cascading_triple_deg_sum_bound hind heG htrip hemb he0 (a := a) (b := b) (c := c) ⟨hab, hbc, hac, h1, h3, h2⟩
    change deg H a + deg H b + deg H c + 79 ≤ 105 at hcb; omega
  have hsp := graph_triple_edge_split17 H htripH hembM
  have hw0 := hminH w0; have hw1 := hminH w1; have hw2 := hminH w2
  have heM : edgeCount M ≤ 56 := by
    have hsp' : edgeCount H = edgeCount M + deg H w0 + deg H w1 + deg H w2 := hsp
    have heH' : edgeCount H ≤ 80 := heH
    omega
  obtain ⟨k1, k2, n1, n2, e1, e2, A, hk1, hk1_le, hksum, hn1, hn2, hnsum, hcntA, he1, he2, hbud, hadjA⟩ := hjoin
  obtain ⟨_, hn1_eq⟩ := lemma_H2_r14_unique_join_has_apex hk1 hk1_le hksum hn1 hn2 hnsum he1 he2 (Nat.le_trans hbud heM)
  have hcntA1 : countFin A = 1 := by rw [hcntA, hn1_eq]
  obtain ⟨uM, huA⟩ := exists_of_countFin_pos (by omega : 0 < countFin A)
  have hotherF : ∀ vM : Fin 14, vM ≠ uM → A vM = false := by
    intro vM hne
    cases h : A vM
    · rfl
    · exfalso; have h2 := countFin_ge_2 (Ne.symm hne) huA h; omega
  have heqM := triple_img_eq_mask rfl w0 w1 w2 htripH.1 htripH.2.1 htripH.2.2.1 embM hembM.1 hembM.2
  have ⟨hu0, hu1, hu2⟩ := hembM.2 uM
  have hapex : ∀ v : Fin 17, v ≠ embM uM → v ≠ w0 → v ≠ w1 → v ≠ w2 → H.adj (embM uM) v = true := by
    intro v hvu hv0 hv1 hv2
    have hm : tripleMask w0 w1 w2 v = true := by
      simp [tripleMask, bne_iff_ne.mpr hv0, bne_iff_ne.mpr hv1, bne_iff_ne.mpr hv2]
    have hin : inImg embM v = true := by rw [heqM v]; exact hm
    obtain ⟨vM, hvM⟩ := (inImg_iff embM v).mp hin
    have hne : vM ≠ uM := fun h => hvu (by rw [← hvM, h])
    rw [← hvM]
    exact hadjA uM vM huA (hotherF vM hne)
  exact lemma_H3_r14_impossible H hminH hmaxH hceil w0 w1 w2 (embM uM)
    htripH.1 htripH.2.2.1 htripH.2.1 hu0 hu1 hu2
    htripH.2.2.2.1 htripH.2.2.2.2.2 htripH.2.2.2.2.1 hapex

/-! ### Shared helpers for `r = 10` (`C = K_5 ∨ C_5`, `R = {10..13}`, `I_2 = {14..16}`) -/

private theorem k5c5_degC_K5 {H : FinGraph 17} (h : IsK5JoinC5 H) (u : Fin 17) (hu : u.val < 5) :
    degIn H setC u = 9 := by
  unfold degIn
  have heq : countFin (fun v : Fin 17 => setC v && H.adj u v) =
      countFin (fun v : Fin 17 => setC v && (v != u)) := by
    apply countFin_congr; intro v
    by_cases hvu : v = u
    · subst hvu; simp [H.loopless]
    · by_cases hvC : v.val < 10
      · have hne : (v != u) = true := bne_iff_ne.mpr hvu
        have hadj : H.adj u v = true := by
          by_cases hv5 : v.val < 5
          · exact h.1 u v hu hv5 (Ne.symm hvu)
          · exact h.2.2 u v hu (by omega) hvC
        simp [setC, hvC, hne, hadj]
      · simp [setC, hvC]
  rw [heq]
  have huC : setC u = true := by simp [setC, (by omega : u.val < 10)]
  have her := countFin_erase setC u huC
  have h10 : countFin setC = 10 := by decide
  omega

private theorem k5c5_degC_C5 {H : FinGraph 17} (h : IsK5JoinC5 H) (u : Fin 17)
    (hu1 : 5 ≤ u.val) (hu2 : u.val < 10) :
    degIn H setC u = 7 := by
  have hK5 : degIn H setK5 u = 5 := by
    unfold degIn
    have hc : countFin (fun v : Fin 17 => setK5 v && H.adj u v) = countFin setK5 := by
      apply countFin_congr; intro v
      cases hv : setK5 v
      · simp
      · have hv5 : v.val < 5 := of_decide_eq_true hv
        have hadj : H.adj u v = true := by rw [H.symm]; exact h.2.2 v u hv5 hu1 hu2
        simp [hadj]
    rw [hc]; decide
  have hC5 : degIn H setC5 u = 2 := by
    unfold degIn
    have hc : countFin (fun v : Fin 17 => setC5 v && H.adj u v) =
        countFin (fun v : Fin 17 => setC5 v &&
          c5Adj ⟨(u.val - 5) % 5, Nat.mod_lt _ (by decide)⟩ ⟨(v.val - 5) % 5, Nat.mod_lt _ (by decide)⟩) := by
      apply countFin_congr; intro v
      cases hv : setC5 v
      · simp
      · simp only [setC5, decide_eq_true_eq, Bool.and_eq_true] at hv
        have hadj := h.2.1 u v hu1 hu2 hv.1 hv.2
        have hmod : (v.val - 5) % 5 = v.val - 5 := Nat.mod_eq_of_lt (by omega)
        simp [hadj, hmod]
    rw [hc]
    have hcases : u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 := by omega
    rcases hcases with hu | hu | hu | hu | hu
    · rw [show (⟨(u.val - 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨0, by decide⟩ from Fin.ext (by dsimp; omega)]; decide
    · rw [show (⟨(u.val - 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨1, by decide⟩ from Fin.ext (by dsimp; omega)]; decide
    · rw [show (⟨(u.val - 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨2, by decide⟩ from Fin.ext (by dsimp; omega)]; decide
    · rw [show (⟨(u.val - 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨3, by decide⟩ from Fin.ext (by dsimp; omega)]; decide
    · rw [show (⟨(u.val - 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨4, by decide⟩ from Fin.ext (by dsimp; omega)]; decide
  unfold degIn at hK5 hC5 ⊢
  have hsp := countFin_split setK5 (fun v => setC v && H.adj u v)
  have h1 : countFin (fun v => setK5 v && (setC v && H.adj u v)) =
      countFin (fun v => setK5 v && H.adj u v) :=
    countFin_congr (fun v => by
      cases hk : setK5 v <;> cases hc : setC v <;> simp
      simp only [setK5, setC, decide_eq_true_eq, decide_eq_false_iff_not] at hk hc; omega)
  have h2 : countFin (fun v => !(setK5 v) && (setC v && H.adj u v)) =
      countFin (fun v => setC5 v && H.adj u v) :=
    countFin_congr (fun v => by
      cases hk : setK5 v <;> cases hc : setC v <;> cases hc5 : setC5 v <;> simp <;>
        (simp only [setK5, setC, setC5, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hk hc hc5; omega))
  omega

private theorem k5c5_edgeCountOn_C {H : FinGraph 17} (h : IsK5JoinC5 H) :
    edgeCountOn H setC = 40 := by
  unfold edgeCountOn
  have hc : sumFin (fun u : Fin 17 => if setC u then degIn H setC u else 0) =
      sumFin (fun u : Fin 17 => if setK5 u then 9 else if setC5 u then 7 else 0) := by
    apply sumFin_congr; intro u
    by_cases h5 : u.val < 5
    · simp [setC, setK5, h5, (by omega : u.val < 10), k5c5_degC_K5 h u h5]
    · by_cases h10 : u.val < 10
      · simp [setC, setK5, setC5, h5, h10, k5c5_degC_C5 h u (by omega) h10]
      · simp [setC, setK5, setC5, h5, h10]
  rw [hc]
  decide

private theorem r10_edge_partition (H : FinGraph 17) (hK5C5 : IsK5JoinC5 H)
    (hi01 : H.adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi02 : H.adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi12 : H.adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false) :
    edgeCount H = 40 + edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 +
      edgeCountBetween H setR setC + edgeCountBetween H setI2 setR + edgeCountOn H setR := by
  have hdeg_sp : ∀ u : Fin 17, deg H u = degIn H setC u + degIn H setR u + degIn H setI2 u := by
    intro u; unfold deg degIn
    have sp1 := countFin_split setC (fun v => H.adj u v)
    have sp2 := countFin_split setR (fun v => !(setC v) && H.adj u v)
    have h1 : countFin (fun v => setR v && (!(setC v) && H.adj u v)) =
        countFin (fun v => setR v && H.adj u v) :=
      countFin_congr (fun v => by
        cases hr : setR v <;> cases hc : setC v <;> simp
        simp only [setR, setC, decide_eq_true_eq, Bool.and_eq_true] at hr hc; omega)
    have h2 : countFin (fun v => !(setR v) && (!(setC v) && H.adj u v)) =
        countFin (fun v => setI2 v && H.adj u v) :=
      countFin_congr (fun v => by
        cases hr : setR v <;> cases hc : setC v <;> cases hi : setI2 v <;> simp <;>
          (simp only [setR, setC, setI2, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hr hc hi; omega))
    omega
  have hI2_zero : edgeCountBetween H setI2 setI2 = 0 := by
    unfold edgeCountBetween
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero 17
    · intro u
      by_cases hu : 14 ≤ u.val
      · simp only [setI2, hu, decide_true, ↓reduceIte]
        apply countFin_eq_zero_iff.mpr; intro v
        by_cases hv : 14 ≤ v.val
        · simp only [setI2, hv, decide_true, Bool.true_and]
          have huc : u.val = 14 ∨ u.val = 15 ∨ u.val = 16 := by omega
          have hvc : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
          have hu_eq : u = ⟨14, lt17_14⟩ ∨ u = ⟨15, lt17_15⟩ ∨ u = ⟨16, lt17_16⟩ := by
            rcases huc with h1 | h1 | h1
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h1))
          have hv_eq : v = ⟨14, lt17_14⟩ ∨ v = ⟨15, lt17_15⟩ ∨ v = ⟨16, lt17_16⟩ := by
            rcases hvc with h2 | h2 | h2
            · exact Or.inl (Fin.ext h2)
            · exact Or.inr (Or.inl (Fin.ext h2))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hu_eq with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl
          · exact H.loopless _
          · exact hi01
          · exact hi02
          · rw [H.symm]; exact hi01
          · exact H.loopless _
          · exact hi12
          · rw [H.symm]; exact hi02
          · rw [H.symm]; exact hi12
          · exact H.loopless _
        · simp [setI2, hv]
      · simp [setI2, hu]
  have hI2C_split : edgeCountBetween H setI2 setC =
      edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 := by
    unfold edgeCountBetween
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    cases hi : setI2 u
    · simp
    · simp only [↓reduceIte]; unfold degIn
      have sp := countFin_split setK5 (fun v => setC v && H.adj u v)
      have h1 : countFin (fun v => setK5 v && (setC v && H.adj u v)) = countFin (fun v => setK5 v && H.adj u v) :=
        countFin_congr (fun v => by
          cases hk : setK5 v <;> cases hc : setC v <;> simp
          simp only [setK5, setC, decide_eq_true_eq, decide_eq_false_iff_not] at hk hc; omega)
      have h2 : countFin (fun v => !(setK5 v) && (setC v && H.adj u v)) = countFin (fun v => setC5 v && H.adj u v) :=
        countFin_congr (fun v => by
          cases hk : setK5 v <;> cases hc : setC v <;> cases hc5 : setC5 v <;> simp <;>
            (simp only [setK5, setC, setC5, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hk hc hc5; omega))
      omega
  have hpart : ∀ g : Fin 17 → Nat,
      sumFin g =
      sumFin (fun u => if setC u then g u else 0) +
      sumFin (fun u => if setR u then g u else 0) +
      sumFin (fun u => if setI2 u then g u else 0) := by
    intro g; rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro u
    cases hc : setC u <;> cases hr : setR u <;> cases hi : setI2 u <;> simp <;>
      (simp only [setC, setR, setI2, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hc hr hi; omega)
  have h2 : edgeCount2 H =
      sumFin (fun u => if setC u then degIn H setC u else 0) +
      sumFin (fun u => if setR u then degIn H setR u else 0) +
      2 * edgeCountBetween H setR setC +
      2 * edgeCountBetween H setI2 setC +
      2 * edgeCountBetween H setI2 setR := by
    unfold edgeCount2
    rw [sumFin_congr hdeg_sp, sumFin_add, sumFin_add, hpart (degIn H setC),
        hpart (degIn H setR), hpart (degIn H setI2)]
    have sCR := degIn_symm_sum H setC setR
    have sCI := degIn_symm_sum H setC setI2
    have sRI := degIn_symm_sum H setR setI2
    unfold edgeCountBetween at hI2_zero ⊢
    omega
  have heC := k5c5_edgeCountOn_C hK5C5
  have hevC := even_sumFin_masked_adj H setC
  have hevR := even_sumFin_masked_adj H setR
  unfold edgeCount edgeCountOn at heC ⊢
  omega

private theorem r10_indep3_hits_I2 {G : FinGraph 20} {v0 v1 v2 : Fin 20}
    {emb : Fin 17 → Fin 20} (hind : IndepAtMost3 G) (hemb : IsTripleComplement v0 v1 v2 emb)
    (hi01 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi02 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi12 : (induce G emb).adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false)
    (u : Fin 17) (hu : u.val < 14) :
    1 ≤ degIn (induce G emb) setI2 u := by
  let H := induce G emb
  have h14 : emb u ≠ emb ⟨14, lt17_14⟩ := fun h => by
    have := congrArg Fin.val (hemb.1 _ _ h); dsimp at this; omega
  have h15 : emb u ≠ emb ⟨15, lt17_15⟩ := fun h => by
    have := congrArg Fin.val (hemb.1 _ _ h); dsimp at this; omega
  have h16 : emb u ≠ emb ⟨16, lt17_16⟩ := fun h => by
    have := congrArg Fin.val (hemb.1 _ _ h); dsimp at this; omega
  have h45 : emb ⟨14, lt17_14⟩ ≠ emb ⟨15, lt17_15⟩ := fun h => by
    have := congrArg Fin.val (hemb.1 _ _ h); dsimp at this; omega
  have h46 : emb ⟨14, lt17_14⟩ ≠ emb ⟨16, lt17_16⟩ := fun h => by
    have := congrArg Fin.val (hemb.1 _ _ h); dsimp at this; omega
  have h56 : emb ⟨15, lt17_15⟩ ≠ emb ⟨16, lt17_16⟩ := fun h => by
    have := congrArg Fin.val (hemb.1 _ _ h); dsimp at this; omega
  rcases hind (emb u) (emb ⟨14, lt17_14⟩) (emb ⟨15, lt17_15⟩) (emb ⟨16, lt17_16⟩)
      h14 h15 h16 h45 h46 h56 with h | h | h | h | h | h
  · exact countFin_ge_1 (p := fun v => setI2 v && H.adj u v) ⟨14, lt17_14⟩ (by rw [show H.adj u ⟨14, lt17_14⟩ = true from h]; decide)
  · exact countFin_ge_1 (p := fun v => setI2 v && H.adj u v) ⟨15, lt17_15⟩ (by rw [show H.adj u ⟨15, lt17_15⟩ = true from h]; decide)
  · exact countFin_ge_1 (p := fun v => setI2 v && H.adj u v) ⟨16, lt17_16⟩ (by rw [show H.adj u ⟨16, lt17_16⟩ = true from h]; decide)
  · rw [show G.adj (emb ⟨14, lt17_14⟩) (emb ⟨15, lt17_15⟩) = false from hi01] at h
    exact absurd h (by decide)
  · rw [show G.adj (emb ⟨14, lt17_14⟩) (emb ⟨16, lt17_16⟩) = false from hi02] at h
    exact absurd h (by decide)
  · rw [show G.adj (emb ⟨15, lt17_15⟩) (emb ⟨16, lt17_16⟩) = false from hi12] at h
    exact absurd h (by decide)


private theorem r10_common_facts
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G) (hE1 : SatisfiesCorE1 G) (htrip : IsIndepTriple G v0 v1 v2)
    (hemb : IsTripleComplement v0 v1 v2 emb)
    (_hK5C5 : IsK5JoinC5 (induce G emb))
    (hi01 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi02 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi12 : (induce G emb).adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false) :
    (∀ v : Fin 17, 8 ≤ deg (induce G emb) v) ∧
    (5 ≤ edgeCountBetween (induce G emb) setI2 setC5) ∧
    (32 ≤ edgeCountBetween (induce G emb) setR setC +
          edgeCountBetween (induce G emb) setI2 setR +
          2 * edgeCountOn (induce G emb) setR) ∧
    (edgeCountOn (induce G emb) setR ≤ 6) ∧
    (edgeCountBetween (induce G emb) setI2 setR ≤ 12) ∧
    (edgeCountBetween (induce G emb) setI2 setK5 +
     edgeCountBetween (induce G emb) setI2 setC5 +
     edgeCountBetween (induce G emb) setI2 setR =
     deg (induce G emb) ⟨14, lt17_14⟩ +
     deg (induce G emb) ⟨15, lt17_15⟩ +
     deg (induce G emb) ⟨16, lt17_16⟩) := by
  let H := induce G emb
  have hminH : ∀ v : Fin 17, 8 ≤ deg H v := fun v => graph_H_min_deg_8 hE1 htrip hemb v
  have hI2C5 : 5 ≤ edgeCountBetween H setI2 setC5 := by
    rw [edgeCountBetween, degIn_symm_sum H setI2 setC5]
    have hrow : ∀ u : Fin 17, (if setC5 u then 1 else 0) ≤ (if setC5 u then degIn H setI2 u else 0) := by
      intro u; cases hu : setC5 u
      · simp
      · simp only [setC5, decide_eq_true_eq, Bool.and_eq_true] at hu
        simp only [↓reduceIte]
        exact r10_indep3_hits_I2 hind hemb hi01 hi02 hi12 u (by omega)
    have hs := sumFin_le_of_le hrow
    rw [sumFin_eq_countFin] at hs
    have hc5 : countFin setC5 = 5 := by decide
    omega
  have hdegR : 32 ≤ edgeCountBetween H setR setC + edgeCountBetween H setI2 setR + 2 * edgeCountOn H setR := by
    have hrow : ∀ u : Fin 17, (if setR u then 8 else 0) ≤
        (if setR u then degIn H setC u else 0) +
        (if setR u then degIn H setI2 u else 0) +
        (if setR u then degIn H setR u else 0) := by
      intro u; cases hu : setR u
      · simp
      · simp only [↓reduceIte]
        have hsp1 := countFin_split setC (fun v => H.adj u v)
        have hsp2 := countFin_split setR (fun v => !(setC v) && H.adj u v)
        have h1 : countFin (fun v => setR v && (!(setC v) && H.adj u v)) = degIn H setR u :=
          countFin_congr (fun v => by
            cases hr : setR v <;> cases hc : setC v <;> simp
            simp only [setR, setC, decide_eq_true_eq, Bool.and_eq_true] at hr hc; omega)
        have h2 : countFin (fun v => !(setR v) && (!(setC v) && H.adj u v)) = degIn H setI2 u :=
          countFin_congr (fun v => by
            cases hr : setR v <;> cases hc : setC v <;> cases hi : setI2 v <;> simp <;>
              (simp only [setR, setC, setI2, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hr hc hi; omega))
        have := hminH u; unfold deg degIn at *; omega
    have hs := sumFin_le_of_le hrow
    rw [sumFin_add, sumFin_add] at hs
    have hl : sumFin (fun u : Fin 17 => if setR u then 8 else 0) = 32 := by decide
    have sRI := degIn_symm_sum H setR setI2
    have hevR := even_sumFin_masked_adj H setR
    unfold edgeCountBetween edgeCountOn
    omega
  have heR_le : edgeCountOn H setR ≤ 6 := by
    unfold edgeCountOn
    have hrow : ∀ u : Fin 17, (if setR u then degIn H setR u else 0) ≤ (if setR u then 3 else 0) := by
      intro u; cases hu : setR u
      · simp
      · simp only [↓reduceIte]
        have hle := countFin_le_of_imp (fun v => setR v && H.adj u v) (fun v => setR v && (v != u))
          (fun v hv => by
            have ⟨hr, ha⟩ := (Bool.and_eq_true _ _).mp hv
            have hne : v ≠ u := fun h => by subst h; rw [H.loopless] at ha; exact Bool.false_ne_true ha
            simp [hr, bne_iff_ne.mpr hne])
        have her := countFin_erase setR u hu
        have h4 : countFin setR = 4 := by decide
        unfold degIn; omega
    have hs := sumFin_le_of_le hrow
    have hr : sumFin (fun u : Fin 17 => if setR u then 3 else 0) = 12 := by decide
    omega
  have heI2R_le : edgeCountBetween H setI2 setR ≤ 12 := by
    unfold edgeCountBetween
    have hrow : ∀ u : Fin 17, (if setI2 u then degIn H setR u else 0) ≤ (if setI2 u then 4 else 0) := by
      intro u; cases hu : setI2 u
      · simp
      · simp only [↓reduceIte]
        have hle := countFin_le_of_imp (fun v => setR v && H.adj u v) setR
          (fun v hv => (Bool.and_eq_true _ _).mp hv |>.1)
        have h4 : countFin setR = 4 := by decide
        unfold degIn; omega
    have hs := sumFin_le_of_le hrow
    have hr : sumFin (fun u : Fin 17 => if setI2 u then 4 else 0) = 12 := by decide
    omega
  have hI2M : edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 + edgeCountBetween H setI2 setR =
      deg H ⟨14, lt17_14⟩ + deg H ⟨15, lt17_15⟩ + deg H ⟨16, lt17_16⟩ := by
    have hrow : ∀ u : Fin 17, setI2 u = true →
        deg H u = degIn H setK5 u + degIn H setC5 u + degIn H setR u := by
      intro u hu
      have h14 : 14 ≤ u.val := of_decide_eq_true hu
      have hnoI2 : degIn H setI2 u = 0 := by
        apply countFin_eq_zero_iff.mpr; intro v
        by_cases hv : 14 ≤ v.val
        · simp only [setI2, hv, decide_true, Bool.true_and]
          have huc : u.val = 14 ∨ u.val = 15 ∨ u.val = 16 := by omega
          have hvc : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
          have hu_eq : u = ⟨14, lt17_14⟩ ∨ u = ⟨15, lt17_15⟩ ∨ u = ⟨16, lt17_16⟩ := by
            rcases huc with h1 | h1 | h1
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h1))
          have hv_eq : v = ⟨14, lt17_14⟩ ∨ v = ⟨15, lt17_15⟩ ∨ v = ⟨16, lt17_16⟩ := by
            rcases hvc with h2 | h2 | h2
            · exact Or.inl (Fin.ext h2)
            · exact Or.inr (Or.inl (Fin.ext h2))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hu_eq with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl
          · exact H.loopless _
          · exact hi01
          · exact hi02
          · rw [H.symm]; exact hi01
          · exact H.loopless _
          · exact hi12
          · rw [H.symm]; exact hi02
          · rw [H.symm]; exact hi12
          · exact H.loopless _
        · simp [setI2, hv]
      have sp1 := countFin_split setK5 (fun v => H.adj u v)
      have sp2 := countFin_split setC5 (fun v => !(setK5 v) && H.adj u v)
      have sp3 := countFin_split setR (fun v => !(setC5 v) && (!(setK5 v) && H.adj u v))
      have h1 : countFin (fun v => setC5 v && (!(setK5 v) && H.adj u v)) = degIn H setC5 u :=
        countFin_congr (fun v => by
          cases h5 : setC5 v <;> cases hk : setK5 v <;> simp
          simp only [setC5, setK5, decide_eq_true_eq, Bool.and_eq_true] at h5 hk; omega)
      have h2 : countFin (fun v => setR v && (!(setC5 v) && (!(setK5 v) && H.adj u v))) = degIn H setR u :=
        countFin_congr (fun v => by
          cases hr : setR v <;> cases h5 : setC5 v <;> cases hk : setK5 v <;> simp <;>
            (simp only [setR, setC5, setK5, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hr h5 hk; omega))
      have h3 : countFin (fun v => !(setR v) && (!(setC5 v) && (!(setK5 v) && H.adj u v))) = degIn H setI2 u :=
        countFin_congr (fun v => by
          cases hr : setR v <;> cases h5 : setC5 v <;> cases hk : setK5 v <;> cases hi : setI2 v <;> simp <;>
            (simp only [setR, setC5, setK5, setI2, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hr h5 hk hi; omega))
      unfold deg degIn at *; omega
    unfold edgeCountBetween
    rw [← sumFin_add, ← sumFin_add]
    have hc : sumFin (fun u : Fin 17 =>
        (if setI2 u then degIn H setK5 u else 0) +
        (if setI2 u then degIn H setC5 u else 0) +
        (if setI2 u then degIn H setR u else 0)) =
        sumFin (fun u : Fin 17 => if setI2 u then deg H u else 0) := by
      apply sumFin_congr; intro u
      cases hu : setI2 u
      · simp
      · simp [hrow u hu]
    rw [hc]
    have e16 := sumFin_erase_masked setI2 (deg H) ⟨16, lt17_16⟩ (by decide)
    have e15 := sumFin_erase_masked (fun u : Fin 17 => setI2 u && (u != ⟨16, lt17_16⟩)) (deg H) ⟨15, lt17_15⟩ (by decide)
    have e14 := sumFin_erase_masked (fun u : Fin 17 => setI2 u && (u != ⟨16, lt17_16⟩) && (u != ⟨15, lt17_15⟩)) (deg H) ⟨14, lt17_14⟩ (by decide)
    have hz : sumFin (fun u : Fin 17 => if setI2 u && (u != ⟨16, lt17_16⟩) && (u != ⟨15, lt17_15⟩) && (u != ⟨14, lt17_14⟩) then deg H u else 0) = 0 := by
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero 17
      · intro u
        have hf : (setI2 u && (u != ⟨16, lt17_16⟩) && (u != ⟨15, lt17_15⟩) && (u != ⟨14, lt17_14⟩)) = false := by
          by_cases h14 : 14 ≤ u.val
          · have huc : u.val = 14 ∨ u.val = 15 ∨ u.val = 16 := by omega
            rcases huc with h | h | h
            · rw [show u = ⟨14, lt17_14⟩ from Fin.ext h]; decide
            · rw [show u = ⟨15, lt17_15⟩ from Fin.ext h]; decide
            · rw [show u = ⟨16, lt17_16⟩ from Fin.ext h]; decide
          · simp [setI2, h14]
        rw [hf]; rfl
    rw [hz, Nat.zero_add] at e14
    rw [← e16, ← e15, ← e14]
  exact ⟨hminH, hI2C5, hdegR, heR_le, heI2R_le, hI2M⟩

private theorem degIn_I2_eq_sum (H : FinGraph 17) (u : Fin 17) :
    degIn H setI2 u =
      (if H.adj u ⟨14, lt17_14⟩ then 1 else 0) +
      (if H.adj u ⟨15, lt17_15⟩ then 1 else 0) +
      (if H.adj u ⟨16, lt17_16⟩ then 1 else 0) := by
  unfold degIn
  rw [← sumFin_eq_countFin]
  have e16 := sumFin_erase_masked setI2 (fun v => if H.adj u v then 1 else 0) ⟨16, lt17_16⟩ (by decide)
  have e15 := sumFin_erase_masked (fun v => setI2 v && (v != ⟨16, lt17_16⟩)) (fun v => if H.adj u v then 1 else 0) ⟨15, lt17_15⟩ (by decide)
  have e14 := sumFin_erase_masked (fun v => setI2 v && (v != ⟨16, lt17_16⟩) && (v != ⟨15, lt17_15⟩)) (fun v => if H.adj u v then 1 else 0) ⟨14, lt17_14⟩ (by decide)
  have hz : sumFin (fun v : Fin 17 => if setI2 v && (v != ⟨16, lt17_16⟩) && (v != ⟨15, lt17_15⟩) && (v != ⟨14, lt17_14⟩) then (if H.adj u v then 1 else 0) else 0) = 0 := by
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero 17
    · intro v
      have hf : (setI2 v && (v != ⟨16, lt17_16⟩) && (v != ⟨15, lt17_15⟩) && (v != ⟨14, lt17_14⟩)) = false := by
        by_cases h14 : 14 ≤ v.val
        · have hvc : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
          rcases hvc with h | h | h
          · rw [show v = ⟨14, lt17_14⟩ from Fin.ext h]; decide
          · rw [show v = ⟨15, lt17_15⟩ from Fin.ext h]; decide
          · rw [show v = ⟨16, lt17_16⟩ from Fin.ext h]; decide
        · simp [setI2, h14]
      rw [hf]; rfl
  have heq : sumFin (fun v : Fin 17 => if setI2 v && H.adj u v then 1 else 0) =
      sumFin (fun v : Fin 17 => if setI2 v then (if H.adj u v then 1 else 0) else 0) :=
    sumFin_congr (fun v => by cases setI2 v <;> cases H.adj u v <;> simp)
  rw [hz, Nat.zero_add] at e14
  rw [heq, ← e16, ← e15, ← e14]

private theorem deg_split_CRI (H : FinGraph 17) (u : Fin 17) :
    deg H u = degIn H setC u + degIn H setR u + degIn H setI2 u := by
  unfold deg degIn
  have sp1 := countFin_split setC (fun v => H.adj u v)
  have sp2 := countFin_split setR (fun v => !(setC v) && H.adj u v)
  have h1 : countFin (fun v => setR v && (!(setC v) && H.adj u v)) =
      countFin (fun v => setR v && H.adj u v) :=
    countFin_congr (fun v => by
      cases hr : setR v <;> cases hc : setC v <;> simp
      simp only [setR, setC, decide_eq_true_eq, Bool.and_eq_true] at hr hc; omega)
  have h2 : countFin (fun v => !(setR v) && (!(setC v) && H.adj u v)) =
      countFin (fun v => setI2 v && H.adj u v) :=
    countFin_congr (fun v => by
      cases hr : setR v <;> cases hc : setC v <;> cases hi : setI2 v <;> simp <;>
        (simp only [setR, setC, setI2, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hr hc hi; omega))
  omega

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
  let H := induce G emb
  obtain ⟨hminH, hI2C5, hdegR, heR_le, _, _⟩ :=
    r10_common_facts hind hE1 htrip hemb hK5C5 hi01 hi02 hi12
  have hceil : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c →
      H.adj a b = false → H.adj a c = false → H.adj b c = false →
      deg H a + deg H b + deg H c ≤ 25 := fun a b c hab hac hbc h1 h2 h3 => by
    have hcb := graph_cascading_triple_deg_sum_bound hind heG htrip hemb he0 (a := a) (b := b) (c := c) ⟨hab, hbc, hac, h1, h3, h2⟩
    change deg H a + deg H b + deg H c + 80 ≤ 105 at hcb; omega
  have hI2K5 : 10 ≤ edgeCountBetween H setI2 setK5 := by
    rw [edgeCountBetween, degIn_symm_sum H setI2 setK5]
    have hrow : ∀ u : Fin 17, (if setK5 u then 2 else 0) ≤ (if setK5 u then degIn H setI2 u else 0) := by
      intro u; cases hu : setK5 u
      · simp
      · simp only [↓reduceIte]
        have hu5 : u.val < 5 := of_decide_eq_true hu
        have h1 := r10_indep3_hits_I2 hind hemb hi01 hi02 hi12 u (by omega)
        have hC9 := k5c5_degC_K5 hK5C5 u hu5
        have hdu : 10 ≤ deg H u := by
          have hs := deg_split_CRI H u
          change deg H u = degIn H setC u + degIn H setR u + degIn H setI2 u at hs
          have hC9' : degIn H setC u = 9 := hC9
          have h1' : 1 ≤ degIn H setI2 u := h1
          omega
        have hclq : ∀ x y : Fin 17, u ≠ x → u ≠ y → x ≠ y →
            H.adj u x = false → H.adj u y = false → H.adj x y = true :=
          fun x y hux huy hxy hn1 hn2 =>
            cascading_e80_deg10_clique H hminH hceil hux huy hxy hn1 hn2 hdu
        have h2 := cascading_clique_I2_at_least_two H
          (w := u) (w0 := ⟨14, lt17_14⟩) (w1 := ⟨15, lt17_15⟩) (w2 := ⟨16, lt17_16⟩)
          (fun h => by subst h; simp at hu5) (fun h => by subst h; simp at hu5)
          (fun h => by subst h; simp at hu5) (by decide) (by decide) (by decide)
          hi01 hi02 hi12 hclq
        rw [degIn_I2_eq_sum]; exact h2
    have hs := sumFin_le_of_le hrow
    have hl : sumFin (fun u : Fin 17 => if setK5 u then 2 else 0) = 10 := by decide
    omega
  have hpart := r10_edge_partition H hK5C5 hi01 hi02 hi12
  have heH' : edgeCount H ≤ 80 := heH
  have hsumH : 40 + edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 +
      edgeCountBetween H setR setC + edgeCountBetween H setI2 setR + edgeCountOn H setR ≤ 80 := by
    omega
  exact lemma_H3_r10_e80_impossible rfl hI2K5 hI2C5 hsumH hdegR heR_le

private theorem k5_k1_ge_and_isolated
    {G : FinGraph 20} {v0 v1 v2 : Fin 20} {emb : Fin 17 → Fin 20}
    (hind : IndepAtMost3 G) (_hE1 : SatisfiesCorE1 G) (heG : edgeCount G ≤ 108)
    (htrip : IsIndepTriple G v0 v1 v2) (hemb : IsTripleComplement v0 v1 v2 emb)
    (he0 : ∀ a b c : Fin 20, IsIndepTriple G a b c →
      ∀ emb' : Fin 17 → Fin 20, IsTripleComplement a b c emb' →
        79 ≤ edgeCount (induce G emb'))
    (hK5C5 : IsK5JoinC5 (induce G emb))
    (hi01 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ = false)
    (hi02 : (induce G emb).adj ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ = false)
    (hi12 : (induce G emb).adj ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ = false)
    (heI2K5_le : edgeCountBetween (induce G emb) setI2 setK5 ≤ 7)
    (hd14 : deg (induce G emb) ⟨14, lt17_14⟩ = 8)
    (hd15 : deg (induce G emb) ⟨15, lt17_15⟩ = 8)
    (hd16 : deg (induce G emb) ⟨16, lt17_16⟩ = 8) :
    ∃ u0 u1 u2 : Fin 17,
      u0.val < 5 ∧ u1.val < 5 ∧ u2.val < 5 ∧
      u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
      degIn (induce G emb) setI2 u0 = 1 ∧
      degIn (induce G emb) setI2 u1 = 1 ∧
      degIn (induce G emb) setI2 u2 = 1 ∧
      (∀ r : Fin 17, 10 ≤ r.val → r.val < 14 → (induce G emb).adj u0 r = false) ∧
      (∀ r : Fin 17, 10 ≤ r.val → r.val < 14 → (induce G emb).adj u1 r = false) ∧
      (∀ r : Fin 17, 10 ≤ r.val → r.val < 14 → (induce G emb).adj u2 r = false) := by
  let H := induce G emb
  let isK1 : Fin 17 → Bool := fun u => setK5 u && (degIn H setI2 u == 1)
  have hk1_ge : 3 ≤ countFin isK1 := by
    have hrow : ∀ u : Fin 17, (if setK5 u then 2 else 0) ≤
        (if setK5 u then degIn H setI2 u else 0) + (if isK1 u then 1 else 0) := by
      intro u; cases hu : setK5 u
      · simp [isK1, hu]
      · have hu5 : u.val < 5 := of_decide_eq_true hu
        have h1 := r10_indep3_hits_I2 hind hemb hi01 hi02 hi12 u (by omega)
        cases hdeg1 : (degIn H setI2 u == 1)
        · have hne : degIn H setI2 u ≠ 1 := fun h => by simp [h] at hdeg1
          have h1' : 1 ≤ degIn H setI2 u := h1
          simp only [isK1, hu, Bool.true_and, ↓reduceIte]; omega
        · have heq1 : degIn H setI2 u = 1 := beq_iff_eq.mp hdeg1
          simp [isK1, hu, heq1]
    have hs := sumFin_le_of_le hrow
    rw [sumFin_add, sumFin_eq_countFin] at hs
    have h2 : sumFin (fun u : Fin 17 => if setK5 u then 2 else 0) = 10 := by decide
    have hsym := degIn_symm_sum H setI2 setK5
    have hle' : sumFin (fun u : Fin 17 => if setK5 u then degIn H setI2 u else 0) ≤ 7 := by
      unfold edgeCountBetween at heI2K5_le; rw [← hsym]; exact heI2K5_le
    omega
  obtain ⟨u0, hu0, c0⟩ := pick_from_countFin_pos (p := isK1) (by omega)
  obtain ⟨u1, hu1, c1⟩ := pick_from_countFin_pos (p := fun x => isK1 x && (x != u0)) (by omega)
  obtain ⟨u2, hu2, _⟩ := pick_from_countFin_pos (p := fun x => isK1 x && (x != u0) && (x != u1)) (by omega)
  simp only [Bool.and_eq_true, bne_iff_ne, isK1, beq_iff_eq, setK5, decide_eq_true_eq] at hu0 hu1 hu2
  have hiso : ∀ u : Fin 17, u.val < 5 → degIn H setI2 u = 1 →
      ∀ r : Fin 17, 10 ≤ r.val → r.val < 14 → H.adj u r = false := by
    intro u hu5 hdI2 r hr1 hr2
    have hC9 := k5c5_degC_K5 hK5C5 u hu5
    have hsum := degIn_I2_eq_sum H u
    have hle10 : deg H u ≤ 10 := by
      have hceil_u : ∀ wa wb : Fin 17, 14 ≤ wa.val → 14 ≤ wb.val → wa ≠ wb →
          H.adj wa wb = false → deg H wa = 8 → deg H wb = 8 →
          H.adj u wa = false → H.adj u wb = false → deg H u ≤ 10 := by
        intro wa wb hwa hwb hne hnab hda hdb hua hub
        have h1 : u ≠ wa := fun h => by subst h; omega
        have h2 : u ≠ wb := fun h => by subst h; omega
        have hcb := graph_cascading_triple_deg_sum_bound hind heG htrip hemb he0
          (a := u) (b := wa) (c := wb) ⟨h1, hne, h2, hua, hnab, hub⟩
        change deg H u + deg H wa + deg H wb + 79 ≤ 105 at hcb; omega
      cases a4 : H.adj u ⟨14, lt17_14⟩ <;> cases a5 : H.adj u ⟨15, lt17_15⟩ <;>
        cases a6 : H.adj u ⟨16, lt17_16⟩
      · rw [a4, a5, a6, hdI2] at hsum; simp at hsum
      · exact hceil_u ⟨14, lt17_14⟩ ⟨15, lt17_15⟩ (by decide) (by decide) (by decide) hi01 hd14 hd15 a4 a5
      · exact hceil_u ⟨14, lt17_14⟩ ⟨16, lt17_16⟩ (by decide) (by decide) (by decide) hi02 hd14 hd16 a4 a6
      · rw [a4, a5, a6, hdI2] at hsum; simp at hsum
      · exact hceil_u ⟨15, lt17_15⟩ ⟨16, lt17_16⟩ (by decide) (by decide) (by decide) hi12 hd15 hd16 a5 a6
      · rw [a4, a5, a6, hdI2] at hsum; simp at hsum
      · rw [a4, a5, a6, hdI2] at hsum; simp at hsum
      · rw [a4, a5, a6, hdI2] at hsum; simp at hsum
    have hR0 : degIn H setR u = 0 := by
      have hs := deg_split_CRI H u
      change deg H u = degIn H setC u + degIn H setR u + degIn H setI2 u at hs
      have hC9' : degIn H setC u = 9 := hC9
      omega
    cases h : H.adj u r
    · rfl
    · exfalso
      have := countFin_ge_1 (p := fun v => setR v && H.adj u v) r
        (by simp [setR, hr1, hr2, h])
      unfold degIn at hR0; omega
  exact ⟨u0, u1, u2, hu0.1, hu1.1.1, hu2.1.1.1,
    hu1.2.symm, hu2.1.2.symm, hu2.2.symm,
    hu0.2, hu1.1.2, hu2.1.1.2,
    hiso u0 hu0.1 hu0.2, hiso u1 hu1.1.1 hu1.1.2, hiso u2 hu2.1.1.1 hu2.1.1.2⟩

private theorem k5c5_canonical_colC (H : FinGraph 17) (hK5C5 : IsK5JoinC5 H)
    {u0 u1 u2 : Fin 17}
    (hu0 : u0.val < 5) (hu1 : u1.val < 5) (hu2 : u2.val < 5)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2) :
    ∃ colC : Fin 17 → Fin 8,
      (∀ u v : Fin 17, u.val < 10 → v.val < 10 → H.adj u v = true → colC u ≠ colC v) ∧
      (∀ v : Fin 17, v.val < 10 → colC v = ⟨0, lt8_0⟩ → v = u0) ∧
      (∀ v : Fin 17, v.val < 10 → colC v = ⟨1, lt8_1⟩ → v = u1) ∧
      (∀ v : Fin 17, v.val < 10 → colC v = ⟨2, lt8_2⟩ → v = u2) ∧
      colC u0 = ⟨0, lt8_0⟩ ∧ colC u1 = ⟨1, lt8_1⟩ ∧ colC u2 = ⟨2, lt8_2⟩ := by
  let isRem : Fin 17 → Bool := fun v => setK5 v && (v != u0) && (v != u1) && (v != u2)
  have hcnt : countFin isRem = 2 := by
    have h5 : countFin setK5 = 5 := by decide
    have e0 := countFin_erase setK5 u0 (by simp [setK5, hu0])
    have e1 := countFin_erase (fun v => setK5 v && (v != u0)) u1 (by
      simp [setK5, hu1, bne_iff_ne.mpr h01.symm])
    have e2 := countFin_erase (fun v => setK5 v && (v != u0) && (v != u1)) u2 (by
      simp [setK5, hu2, bne_iff_ne.mpr h02.symm, bne_iff_ne.mpr h12.symm])
    have e2' : countFin isRem + 1 = countFin (fun v => setK5 v && (v != u0) && (v != u1)) := e2
    omega
  obtain ⟨u3, hu3, _⟩ := pick_from_countFin_pos (p := isRem) (by omega)
  simp only [isRem, Bool.and_eq_true, bne_iff_ne, setK5, decide_eq_true_eq] at hu3
  let colC : Fin 17 → Fin 8 := fun v =>
    if v = u0 then ⟨0, by decide⟩
    else if v = u1 then ⟨1, by decide⟩
    else if v = u2 then ⟨2, by decide⟩
    else if v = u3 then ⟨3, by decide⟩
    else if v.val < 5 then ⟨4, by decide⟩
    else if v.val = 5 || v.val = 7 then ⟨5, by decide⟩
    else if v.val = 6 || v.val = 8 then ⟨6, by decide⟩
    else ⟨7, by decide⟩
  have hK5_inj : ∀ a b : Fin 17, a.val < 5 → b.val < 5 → a ≠ b → colC a ≠ colC b := by
    intro a b ha hb hne heq
    have hc_val : ∀ x : Fin 17, x.val < 5 →
        (x = u0 ∧ colC x = ⟨0, by decide⟩) ∨
        (x = u1 ∧ colC x = ⟨1, by decide⟩) ∨
        (x = u2 ∧ colC x = ⟨2, by decide⟩) ∨
        (x = u3 ∧ colC x = ⟨3, by decide⟩) ∨
        (x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ colC x = ⟨4, by decide⟩) := by
      intro x hx
      by_cases h0 : x = u0
      · exact Or.inl ⟨h0, by simp [colC, h0]⟩
      · by_cases h1 : x = u1
        · exact Or.inr (Or.inl ⟨h1, by simp [colC, h1, h01.symm]⟩)
        · by_cases h2 : x = u2
          · exact Or.inr (Or.inr (Or.inl ⟨h2, by simp [colC, h2, h02.symm, h12.symm]⟩))
          · by_cases h3 : x = u3
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by simp [colC, h3, hu3.1.1.2, hu3.1.2, hu3.2]⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, by simp [colC, h0, h1, h2, h3, hx]⟩)))
    have hrem : countFin (fun v : Fin 17 => isRem v && (v != u3)) = 1 := by
      have h3p : isRem u3 = true := by
        simp [isRem, setK5, hu3.1.1.1, bne_iff_ne.mpr hu3.1.1.2,
          bne_iff_ne.mpr hu3.1.2, bne_iff_ne.mpr hu3.2]
      have := countFin_erase isRem u3 h3p; omega
    rcases hc_val a ha with ⟨ha', hca⟩ | ⟨ha', hca⟩ | ⟨ha', hca⟩ | ⟨ha', hca⟩ | ⟨an0, an1, an2, an3, hca⟩ <;>
    rcases hc_val b hb with ⟨hb', hcb⟩ | ⟨hb', hcb⟩ | ⟨hb', hcb⟩ | ⟨hb', hcb⟩ | ⟨bn0, bn1, bn2, bn3, hcb⟩
    · exact hne (ha'.trans hb'.symm)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · exact hne (ha'.trans hb'.symm)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · exact hne (ha'.trans hb'.symm)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · exact hne (ha'.trans hb'.symm)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    · rw [hca, hcb] at heq; exact absurd heq (by decide)
    -- Only case left: both a and b are in isRem \ {u3}, which has size 1!
    have hpa : (isRem a && (a != u3)) = true := by
      simp [isRem, setK5, ha, bne_iff_ne.mpr an0, bne_iff_ne.mpr an1, bne_iff_ne.mpr an2, bne_iff_ne.mpr an3]
    have hpb : (isRem b && (b != u3)) = true := by
      simp [isRem, setK5, hb, bne_iff_ne.mpr bn0, bne_iff_ne.mpr bn1, bne_iff_ne.mpr bn2, bne_iff_ne.mpr bn3]
    have := countFin_ge_2 (p := fun v => isRem v && (v != u3)) hne hpa hpb; omega
  have hK5_lt : ∀ x : Fin 17, x.val < 5 → (colC x).val < 5 := by
    intro x hx
    change (if x = u0 then (⟨0, by decide⟩ : Fin 8)
      else if x = u1 then ⟨1, by decide⟩
      else if x = u2 then ⟨2, by decide⟩
      else if x = u3 then ⟨3, by decide⟩
      else if x.val < 5 then ⟨4, by decide⟩
      else if x.val = 5 || x.val = 7 then ⟨5, by decide⟩
      else if x.val = 6 || x.val = 8 then ⟨6, by decide⟩
      else ⟨7, by decide⟩).val < 5
    by_cases h0 : x = u0
    · rw [ite_eq_left h0]; decide
    · rw [ite_eq_right h0]
      by_cases h1 : x = u1
      · rw [ite_eq_left h1]; decide
      · rw [ite_eq_right h1]
        by_cases h2 : x = u2
        · rw [ite_eq_left h2]; decide
        · rw [ite_eq_right h2]
          by_cases h3 : x = u3
          · rw [ite_eq_left h3]; decide
          · rw [ite_eq_right h3, ite_eq_left hx]; decide
  have hC5_ge : ∀ x : Fin 17, 5 ≤ x.val → x.val < 10 → 5 ≤ (colC x).val := by
    intro x hx1 hx2
    have h0 : x ≠ u0 := fun h => by subst h; omega
    have h1 : x ≠ u1 := fun h => by subst h; omega
    have h2 : x ≠ u2 := fun h => by subst h; omega
    have h3 : x ≠ u3 := fun h => by subst h; omega
    have h5 : ¬ x.val < 5 := by omega
    have hc : x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 ∨ x.val = 9 := by omega
    rcases hc with h | h | h | h | h
    · dsimp only [colC]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h5]; simp [h]; decide
    · dsimp only [colC]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h5]; simp [h]; decide
    · dsimp only [colC]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h5]; simp [h]; decide
    · dsimp only [colC]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h5]; simp [h]; decide
    · dsimp only [colC]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h5]; simp [h]; decide
  have hval_uniq : ∀ (v : Fin 17) (t : Fin 17) (c : Fin 8),
      v.val < 10 → colC v = c → (t = u0 ∧ c.val = 0 ∨ t = u1 ∧ c.val = 1 ∨ t = u2 ∧ c.val = 2) → v = t := by
    intro v t c hv hcv ht
    have hlt5 : (colC v).val < 5 := by
      rw [hcv]; rcases ht with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hv5 : v.val < 5 := by
      by_cases h : v.val < 5
      · exact h
      · have := hC5_ge v (by omega) hv; omega
    by_cases h0 : v = u0
    · rw [h0] at hcv
      have : c.val = 0 := by rw [← hcv]; simp [colC]
      rcases ht with ⟨rfl, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
      · exact h0
      · omega
      · omega
    · by_cases h1 : v = u1
      · rw [h1] at hcv
        have : c.val = 1 := by rw [← hcv]; simp [colC, h01.symm]
        rcases ht with ⟨_, hc⟩ | ⟨rfl, _⟩ | ⟨_, hc⟩
        · omega
        · exact h1
        · omega
      · by_cases h2 : v = u2
        · rw [h2] at hcv
          have : c.val = 2 := by rw [← hcv]; simp [colC, h02.symm, h12.symm]
          rcases ht with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨rfl, _⟩
          · omega
          · omega
          · exact h2
        · exfalso
          by_cases h3 : v = u3
          · rw [h3] at hcv
            have hc3 : c.val = 3 := by
              rw [← hcv]; dsimp only [colC]
              rw [ite_eq_right hu3.1.1.2, ite_eq_right hu3.1.2, ite_eq_right hu3.2, ite_eq_left rfl]
            rcases ht with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
          · have hc4 : c.val = 4 := by
              rw [← hcv]; dsimp only [colC]
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hv5]
            rcases ht with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
  refine ⟨colC, ?_,
    fun v hv heq => hval_uniq v u0 ⟨0, lt8_0⟩ hv heq (Or.inl ⟨rfl, rfl⟩),
    fun v hv heq => hval_uniq v u1 ⟨1, lt8_1⟩ hv heq (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    fun v hv heq => hval_uniq v u2 ⟨2, lt8_2⟩ hv heq (Or.inr (Or.inr ⟨rfl, rfl⟩)),
    by simp [colC], by simp [colC, h01.symm], by simp [colC, h02.symm, h12.symm]⟩
  intro a b ha hb hadj heq
  have hne : a ≠ b := fun h => by subst h; rw [H.loopless] at hadj; exact Bool.false_ne_true hadj
  by_cases ha5 : a.val < 5 <;> by_cases hb5 : b.val < 5
  · exact hK5_inj a b ha5 hb5 hne heq
  · have hlt := hK5_lt a ha5; have hge := hC5_ge b (by omega) hb; rw [heq] at hlt; omega
  · have hlt := hK5_lt b hb5; have hge := hC5_ge a (by omega) ha; rw [heq] at hge; omega
  · have hac : a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 := by omega
    have hbc : b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 := by omega
    have an0 : a ≠ u0 := fun h => by subst h; omega
    have an1 : a ≠ u1 := fun h => by subst h; omega
    have an2 : a ≠ u2 := fun h => by subst h; omega
    have an3 : a ≠ u3 := fun h => by subst h; omega
    have bn0 : b ≠ u0 := fun h => by subst h; omega
    have bn1 : b ≠ u1 := fun h => by subst h; omega
    have bn2 : b ≠ u2 := fun h => by subst h; omega
    have bn3 : b ≠ u3 := fun h => by subst h; omega
    have hc5 := hK5C5.2.1 a b (by omega) ha (by omega) hb
    rw [hc5] at hadj
    rcases hac with h1 | h1 | h1 | h1 | h1 <;> rcases hbc with h2 | h2 | h2 | h2 | h2 <;>
      simp [colC, c5Adj, an0, an1, an2, an3, bn0, bn1, bn2, bn3, h1, h2] at hadj heq

private theorem edgeCountBetween_I2_R_eq_12_full (H : FinGraph 17)
    (heI2R : edgeCountBetween H setI2 setR = 12) :
    ∀ w r : Fin 17, 14 ≤ w.val → 10 ≤ r.val → r.val < 14 → H.adj w r = true := by
  have hall : ∀ w : Fin 17, setI2 w = true → degIn H setR w = 4 := by
    intro w hw
    have hle : ∀ u : Fin 17, (if setI2 u then degIn H setR u else 0) ≤ (if setI2 u then 4 else 0) := by
      intro u; cases hu : setI2 u
      · simp
      · simp only [↓reduceIte]
        have := countFin_le_of_imp (fun v => setR v && H.adj u v) setR
          (fun v hv => (Bool.and_eq_true _ _).mp hv |>.1)
        have h4 : countFin setR = 4 := by decide
        unfold degIn; omega
    by_cases hlt : degIn H setR w < 4
    · exfalso
      have er := sumFin_erase_masked setI2 (degIn H setR) w hw
      have hrest := sumFin_le_of_le (f := fun u => if setI2 u && (u != w) then degIn H setR u else 0)
        (g := fun u => if setI2 u && (u != w) then 4 else 0) (fun u => by
          cases hu : (setI2 u && (u != w))
          · simp
          · simp only [↓reduceIte]
            have := countFin_le_of_imp (fun v => setR v && H.adj u v) setR
              (fun v hv => (Bool.and_eq_true _ _).mp hv |>.1)
            have h4 : countFin setR = 4 := by decide
            unfold degIn; omega)
      have her4 := sumFin_erase_masked setI2 (fun _ => 4) w hw
      have h12 : sumFin (fun u : Fin 17 => if setI2 u then 4 else 0) = 12 := by decide
      unfold edgeCountBetween at heI2R
      omega
    · have h4 := hle w; simp only [hw, ↓reduceIte] at h4; omega
  intro w r hw hr1 hr2
  have hw4 := hall w (by simp [setI2, hw])
  cases h : H.adj w r
  · exfalso
    have hle := countFin_le_of_imp (fun v => setR v && H.adj w v) (fun v => setR v && (v != r))
      (fun v hv => by
        have ⟨hvr, ha⟩ := (Bool.and_eq_true _ _).mp hv
        have hne : v ≠ r := fun heq => by subst heq; rw [h] at ha; exact Bool.false_ne_true ha
        simp [hvr, bne_iff_ne.mpr hne])
    have her := countFin_erase setR r (by simp [setR, hr1, hr2])
    have h4 : countFin setR = 4 := by decide
    unfold degIn at hw4; omega
  · rfl

private theorem degC_I2_lt_5_of_colC (H : FinGraph 17) (colC : Fin 17 → Fin 8)
    (w : Fin 17) (hdegC : degIn H setC w = 4) :
    countFin (fun c5 : Fin 5 =>
      (List.finRange 17).any (fun v => decide (v.val < 10) && H.adj w v &&
        (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) < 5 := by
  have aux : ∀ l : List (Fin 17),
      countFin (fun c5 : Fin 5 => l.any (fun v => decide (v.val < 10) && H.adj w v &&
        (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤
      (l.filter (fun v => setC v && H.adj w v)).length := by
    intro l
    induction l with
    | nil =>
      simp only [List.any_nil, List.filter_nil, List.length_nil]
      have hz := countFin_eq_zero_iff.mpr (fun _ : Fin 5 => rfl); omega
    | cons x xs ih =>
      cases hx : (setC x && H.adj w x)
      · have hx' : (decide (x.val < 10) && H.adj w x) = false := hx
        simp only [List.any_cons, hx', Bool.false_and, Bool.false_or, List.filter_cons,
          hx, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · have hx' : (decide (x.val < 10) && H.adj w x) = true := hx
        simp only [List.any_cons, hx', Bool.true_and, List.filter_cons, hx, ↓reduceIte,
          List.length_cons]
        have hstep : countFin (fun c5 : Fin 5 =>
            (colC x == ⟨c5.val + 3, lt8_add3 c5⟩) ||
            xs.any (fun v => decide (v.val < 10) && H.adj w v &&
              (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤
            countFin (fun c5 : Fin 5 => xs.any (fun v => decide (v.val < 10) && H.adj w v &&
              (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) + 1 := by
          let p0 : Fin 5 → Bool := fun c5 => colC x == ⟨c5.val + 3, lt8_add3 c5⟩
          have hsp := countFin_split p0 (fun c5 => p0 c5 ||
            xs.any (fun v => decide (v.val < 10) && H.adj w v &&
              (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
          have h1 : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
              xs.any (fun v => decide (v.val < 10) && H.adj w v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) ≤ 1 := by
            by_cases hge3 : 3 ≤ (colC x).val
            · let target : Fin 5 := ⟨(colC x).val - 3, by have := (colC x).isLt; omega⟩
              have := countFin_le_of_imp (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                xs.any (fun v => decide (v.val < 10) && H.adj w v && (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))))
                (fun c5 => c5 == target) (fun c5 hc => by
                  have hp := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc |>.1)
                  have hv : c5.val + 3 = (colC x).val := (congrArg Fin.val hp).symm
                  exact beq_iff_eq.mpr (Fin.ext (by dsimp [target]; omega)))
              rw [countFin_singleton] at this; exact this
            · have hz : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                xs.any (fun v => decide (v.val < 10) && H.adj w v && (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) = 0 := by
                apply countFin_eq_zero_iff.mpr; intro c5
                have : p0 c5 = false := by
                  cases h : p0 c5
                  · rfl
                  · exfalso; have hv := congrArg Fin.val (beq_iff_eq.mp h); dsimp at hv; omega
                simp [this]
              omega
          have h2 : countFin (fun c5 : Fin 5 => !(p0 c5) && (p0 c5 ||
              xs.any (fun v => decide (v.val < 10) && H.adj w v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) ≤
              countFin (fun c5 : Fin 5 => xs.any (fun v => decide (v.val < 10) && H.adj w v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) :=
            countFin_le_of_imp _ _ (fun c5 hc => by cases hp : p0 c5 <;> simp_all)
          have hsp' : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
              xs.any (fun v => decide (v.val < 10) && H.adj w v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) +
              countFin (fun c5 : Fin 5 => !(p0 c5) && (p0 c5 ||
              xs.any (fun v => decide (v.val < 10) && H.adj w v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) =
              countFin (fun c5 : Fin 5 => p0 c5 ||
              xs.any (fun v => decide (v.val < 10) && H.adj w v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) := hsp
          change countFin (fun c5 : Fin 5 => p0 c5 ||
              xs.any (fun v => decide (v.val < 10) && H.adj w v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤ _
          omega
        omega
  have hlen : ((List.finRange 17).filter (fun v => setC v && H.adj w v)).length = degIn H setC w :=
    filter_finRange_len 17 _
  have := aux (List.finRange 17)
  omega

private theorem colorable_of_permGraph {n k : Nat} {G : FinGraph n} (σ : Fin n → Fin n)
    (hsurj : ∀ x : Fin n, ∃ i : Fin n, σ i = x) (hcol : Colorable (permGraph G σ) k) :
    Colorable G k := by
  obtain ⟨c, hc⟩ := hcol
  let inv : Fin n → Fin n := fun x => Classical.choose (hsurj x)
  have hinv : ∀ x : Fin n, σ (inv x) = x := fun x => Classical.choose_spec (hsurj x)
  refine ⟨fun x => c (inv x), ?_⟩
  intro u v huv
  exact hc (inv u) (inv v) (by simp only [permGraph, induce, hinv u, hinv v]; exact huv)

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
  let H := induce G emb
  obtain ⟨hminH, hI2C5, hdegR, _, heI2R_le, hI2M⟩ :=
    r10_common_facts hind hE1 htrip hemb hK5C5 hi01 hi02 hi12
  have hpart := r10_edge_partition H hK5C5 hi01 hi02 hi12
  have heH' : edgeCount H = 79 := heH
  have heR' : edgeCountOn H setR = 5 := heR
  have h14g : 8 ≤ deg H ⟨14, lt17_14⟩ := hminH ⟨14, lt17_14⟩
  have h15g : 8 ≤ deg H ⟨15, lt17_15⟩ := hminH ⟨15, lt17_15⟩
  have h16g : 8 ≤ deg H ⟨16, lt17_16⟩ := hminH ⟨16, lt17_16⟩
  change edgeCount H = 40 + edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 + edgeCountBetween H setR setC + edgeCountBetween H setI2 setR + edgeCountOn H setR at hpart
  change edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 + edgeCountBetween H setI2 setR = deg H ⟨14, lt17_14⟩ + deg H ⟨15, lt17_15⟩ + deg H ⟨16, lt17_16⟩ at hI2M
  change 32 ≤ edgeCountBetween H setR setC + edgeCountBetween H setI2 setR + 2 * edgeCountOn H setR at hdegR
  change edgeCountBetween H setI2 setR ≤ 12 at heI2R_le
  change 5 ≤ edgeCountBetween H setI2 setC5 at hI2C5
  have hI2R_eq : edgeCountBetween H setI2 setR = 12 := by omega
  have hI2C_eq : edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 = 12 := by omega
  have hd14 : deg H ⟨14, lt17_14⟩ = 8 := by omega
  have hd15 : deg H ⟨15, lt17_15⟩ = 8 := by omega
  have hd16 : deg H ⟨16, lt17_16⟩ = 8 := by omega
  have hI2K5_le : edgeCountBetween H setI2 setK5 ≤ 7 := by omega
  obtain ⟨u0, u1, u2, hu0, hu1, hu2, h01, h02, h12, _, _, _, hiso0, hiso1, hiso2⟩ :=
    k5_k1_ge_and_isolated hind hE1 heG htrip hemb he0 hK5C5 hi01 hi02 hi12 hI2K5_le hd14 hd15 hd16
  obtain ⟨colC, hcolC_prop, hc0, hc1, hc2, _, _, _⟩ := k5c5_canonical_colC H hK5C5 hu0 hu1 hu2 h01 h02 h12
  have hfullIR := edgeCountBetween_I2_R_eq_12_full H hI2R_eq
  -- Find a non-edge (r0, r1) inside R = {10..13} since edgeCountOn H setR = 5 < 6!
  have hex_nonedge : ∃ r0 r1 : Fin 17, 10 ≤ r0.val ∧ r0.val < 14 ∧
      10 ≤ r1.val ∧ r1.val < 14 ∧ r0 ≠ r1 ∧ H.adj r0 r1 = false := by
    by_cases hno : ∃ r0 r1 : Fin 17, 10 ≤ r0.val ∧ r0.val < 14 ∧
        10 ≤ r1.val ∧ r1.val < 14 ∧ r0 ≠ r1 ∧ H.adj r0 r1 = false
    · exact hno
    · exfalso
      have hfull : ∀ r0 r1 : Fin 17, 10 ≤ r0.val → r0.val < 14 → 10 ≤ r1.val → r1.val < 14 →
          r0 ≠ r1 → H.adj r0 r1 = true := by
        intro r0 r1 h1 h2 h3 h4 hne
        cases ha : H.adj r0 r1
        · exact False.elim (hno ⟨r0, r1, h1, h2, h3, h4, hne, ha⟩)
        · rfl
      have hs : sumFin (fun u : Fin 17 => if setR u then degIn H setR u else 0) = 12 := by
        have hc : sumFin (fun u : Fin 17 => if setR u then degIn H setR u else 0) =
            sumFin (fun u : Fin 17 => if setR u then 3 else 0) := by
          apply sumFin_congr; intro u
          cases hu : setR u
          · simp
          · simp only [↓reduceIte]
            simp only [setR, decide_eq_true_eq, Bool.and_eq_true] at hu
            have hde : degIn H setR u = countFin (fun v : Fin 17 => setR v && (v != u)) := by
              unfold degIn; apply countFin_congr; intro v
              by_cases hv : v = u
              · subst hv; simp [H.loopless]
              · by_cases hvr : 10 ≤ v.val ∧ v.val < 14
                · simp [setR, hvr.1, hvr.2, bne_iff_ne.mpr hv, hfull u v hu.1 hu.2 hvr.1 hvr.2 (Ne.symm hv)]
                · simp [setR, hvr]
            have her := countFin_erase setR u (by simp [setR, hu.1, hu.2])
            have h4 : countFin setR = 4 := by decide
            omega
        rw [hc]; decide
      unfold edgeCountOn at heR'; omega
  obtain ⟨r0, r1, hr0a, hr0b, hr1a, hr1b, hr01_ne, hr01_no⟩ := hex_nonedge
  -- Pick remaining 2 vertices r2, r3 in R \ {r0, r1}
  let remR : Fin 17 → Bool := fun v => setR v && (v != r0) && (v != r1)
  have hcntR : countFin remR = 2 := by
    have h4 : countFin setR = 4 := by decide
    have e0 := countFin_erase setR r0 (by simp [setR, hr0a, hr0b])
    have e1 := countFin_erase (fun v => setR v && (v != r0)) r1 (by
      simp [setR, hr1a, hr1b, bne_iff_ne.mpr hr01_ne.symm])
    change countFin remR + 1 = _ at e1
    omega
  obtain ⟨r2, hr2, c2⟩ := pick_from_countFin_pos (p := remR) (by omega)
  obtain ⟨r3, hr3, _⟩ := pick_from_countFin_pos (p := fun x => remR x && (x != r2)) (by omega)
  simp only [remR, Bool.and_eq_true, bne_iff_ne, setR, decide_eq_true_eq] at hr2 hr3
  -- Free colors in {3..7} for each w ∈ I2
  have hfree : ∀ w : Fin 17, 14 ≤ w.val →
      ∃ c5 : Fin 5, ∀ v : Fin 17, v.val < 10 → H.adj w v = true →
        colC v ≠ ⟨c5.val + 3, by omega⟩ := by
    intro w hw
    have hd8 : deg H w = 8 := by
      have hwc : w.val = 14 ∨ w.val = 15 ∨ w.val = 16 := by omega
      rcases hwc with h | h | h
      · rw [show w = ⟨14, lt17_14⟩ from Fin.ext h]; exact hd14
      · rw [show w = ⟨15, lt17_15⟩ from Fin.ext h]; exact hd15
      · rw [show w = ⟨16, lt17_16⟩ from Fin.ext h]; exact hd16
    have hR4 : degIn H setR w = 4 := by
      have hc : countFin (fun v => setR v && H.adj w v) = countFin setR :=
        countFin_congr (fun v => by
          cases hv : setR v
          · simp
          · simp only [setR, decide_eq_true_eq, Bool.and_eq_true] at hv
            simp [hfullIR w v hw hv.1 hv.2])
      rw [degIn, hc]; decide
    have hI0 : degIn H setI2 w = 0 := by
      apply countFin_eq_zero_iff.mpr; intro v
      by_cases hv : 14 ≤ v.val
      · simp only [setI2, hv, decide_true, Bool.true_and]
        have hwc : w.val = 14 ∨ w.val = 15 ∨ w.val = 16 := by omega
        have hvc : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
        have hw_eq : w = ⟨14, lt17_14⟩ ∨ w = ⟨15, lt17_15⟩ ∨ w = ⟨16, lt17_16⟩ := by
          rcases hwc with h1 | h1 | h1
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext h1))
        have hv_eq : v = ⟨14, lt17_14⟩ ∨ v = ⟨15, lt17_15⟩ ∨ v = ⟨16, lt17_16⟩ := by
          rcases hvc with h2 | h2 | h2
          · exact Or.inl (Fin.ext h2)
          · exact Or.inr (Or.inl (Fin.ext h2))
          · exact Or.inr (Or.inr (Fin.ext h2))
        rcases hw_eq with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl
        · exact H.loopless _
        · exact hi01
        · exact hi02
        · rw [H.symm]; exact hi01
        · exact H.loopless _
        · exact hi12
        · rw [H.symm]; exact hi02
        · rw [H.symm]; exact hi12
        · exact H.loopless _
      · simp [setI2, hv]
    have hC4 : degIn H setC w = 4 := by have := deg_split_CRI H w; omega
    obtain ⟨c5, hc5⟩ := exists_false_of_countFin_lt _ (degC_I2_lt_5_of_colC H colC w hC4)
    refine ⟨c5, ?_⟩
    intro v hv hadj heq
    have htrue : (decide (v.val < 10) && H.adj w v && (colC v == ⟨c5.val + 3, by omega⟩)) = true := by
      simp [hv, hadj, heq]
    have hany : (List.finRange 17).any (fun y => decide (y.val < 10) && H.adj w y && (colC y == ⟨c5.val + 3, lt8_add3 c5⟩)) = true := List.any_eq_true.mpr ⟨v, List.mem_finRange v, htrue⟩
    rw [hany] at hc5; exact Bool.false_ne_true hc5.symm
  obtain ⟨c14, hc14⟩ := hfree ⟨14, lt17_14⟩ (by decide)
  obtain ⟨c15, hc15⟩ := hfree ⟨15, lt17_15⟩ (by decide)
  obtain ⟨c16, hc16⟩ := hfree ⟨16, lt17_16⟩ (by decide)
  -- Explicit proper 8-coloring of H directly (reuses canonical colC + isolated u0,u1,u2 + non-edge r0,r1!)
  let col : Fin 17 → Fin 8 := fun v =>
    if v.val < 10 then colC v
    else if v = r0 || v = r1 then ⟨0, by decide⟩
    else if v = r2 then ⟨1, by decide⟩
    else if v = r3 then ⟨2, by decide⟩
    else if v.val = 14 then ⟨c14.val + 3, by omega⟩
    else if v.val = 15 then ⟨c15.val + 3, by omega⟩
    else ⟨c16.val + 3, by omega⟩
  have hR_mem : ∀ v : Fin 17, 10 ≤ v.val → v.val < 14 → v = r0 ∨ v = r1 ∨ v = r2 ∨ v = r3 := by
    intro v hv1 hv2
    by_cases h0 : v = r0
    · exact Or.inl h0
    · by_cases h1 : v = r1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : v = r2
        · exact Or.inr (Or.inr (Or.inl h2))
        · by_cases h3 : v = r3
          · exact Or.inr (Or.inr (Or.inr h3))
          · exfalso
            have hv' : (setR v && (v != r0) && (v != r1) && (v != r2)) = true := by
              simp [setR, hv1, hv2, bne_iff_ne.mpr h0, bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]
            have hr3' : (setR r3 && (r3 != r0) && (r3 != r1) && (r3 != r2)) = true := by
              simp [setR, hr3.1.1.1.1, hr3.1.1.1.2, bne_iff_ne.mpr hr3.1.1.2, bne_iff_ne.mpr hr3.1.2, bne_iff_ne.mpr hr3.2]
            have := countFin_ge_2 (p := fun x => setR x && (x != r0) && (x != r1) && (x != r2)) h3 hv' hr3'
            omega
  have hCR : ∀ a b : Fin 17, a.val < 10 → 10 ≤ b.val → b.val < 14 →
      H.adj a b = true → col a ≠ col b := by
    intro a b ha hb1 hb2 hab heq
    have hca : col a = colC a := by simp [col, ha]
    rw [hca] at heq
    rcases hR_mem b hb1 hb2 with hb' | hb' | hb' | hb'
    · subst hb'
      have hcb : col b = ⟨0, by decide⟩ := by simp [col, show ¬ b.val < 10 by omega]
      rw [hcb] at heq
      rw [hc0 a ha heq, hiso0 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · subst hb'
      have hcb : col b = ⟨0, by decide⟩ := by simp [col, show ¬ b.val < 10 by omega]
      rw [hcb] at heq
      rw [hc0 a ha heq, hiso0 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · subst hb'
      have hcb : col b = ⟨1, by decide⟩ := by
        simp [col, show ¬ b.val < 10 by omega, hr2.1.2, hr2.2]
      rw [hcb] at heq
      rw [hc1 a ha heq, hiso1 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · subst hb'
      have hcb : col b = ⟨2, by decide⟩ := by
        simp [col, show ¬ b.val < 10 by omega, hr3.1.1.2, hr3.1.2, hr3.2]
      rw [hcb] at heq
      rw [hc2 a ha heq, hiso2 b hb1 hb2] at hab; exact Bool.false_ne_true hab
  have hCI : ∀ a b : Fin 17, a.val < 10 → 14 ≤ b.val → H.adj a b = true → col a ≠ col b := by
    intro a b ha hb hab heq
    have hca : col a = colC a := by simp [col, ha]
    rw [hca] at heq
    have bn0 : b ≠ r0 := fun h => by subst h; omega
    have bn1 : b ≠ r1 := fun h => by subst h; omega
    have bn2 : b ≠ r2 := fun h => by subst h; omega
    have bn3 : b ≠ r3 := fun h => by rw [h] at hb; omega
    have hba : H.adj b a = true := by rw [H.symm]; exact hab
    have hbc : b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
    rcases hbc with h | h | h
    · have hcb : col b = ⟨c14.val + 3, by omega⟩ := by simp [col, bn0, bn1, bn2, bn3, h]
      rw [hcb] at heq; rw [show b = ⟨14, lt17_14⟩ from Fin.ext h] at hba
      exact hc14 a ha hba heq
    · have hcb : col b = ⟨c15.val + 3, by omega⟩ := by simp [col, bn0, bn1, bn2, bn3, h]
      rw [hcb] at heq; rw [show b = ⟨15, lt17_15⟩ from Fin.ext h] at hba
      exact hc15 a ha hba heq
    · have hcb : col b = ⟨c16.val + 3, by omega⟩ := by simp [col, bn0, bn1, bn2, bn3, h]
      rw [hcb] at heq; rw [show b = ⟨16, lt17_16⟩ from Fin.ext h] at hba
      exact hc16 a ha hba heq
  have hRI : ∀ a b : Fin 17, 10 ≤ a.val → a.val < 14 → 14 ≤ b.val → col a ≠ col b := by
    intro a b ha1 ha2 hb heq
    have hva : (col a).val < 3 := by
      rcases hR_mem a ha1 ha2 with ha' | ha' | ha' | ha'
      · subst ha'; simp [col, show ¬ a.val < 10 by omega]
      · subst ha'; simp [col, show ¬ a.val < 10 by omega]
      · subst ha'; simp [col, show ¬ a.val < 10 by omega, hr2.1.2, hr2.2]
      · subst ha'; simp [col, show ¬ a.val < 10 by omega, hr3.1.1.2, hr3.1.2, hr3.2]
    have hvb : 3 ≤ (col b).val := by
      have bn0 : b ≠ r0 := fun h => by subst h; omega
      have bn1 : b ≠ r1 := fun h => by subst h; omega
      have bn2 : b ≠ r2 := fun h => by subst h; omega
      have bn3 : b ≠ r3 := fun h => by rw [h] at hb; omega
      have hbc : b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
      rcases hbc with h | h | h <;> simp [col, bn0, bn1, bn2, bn3, h]
    rw [heq] at hva; omega
  refine ⟨col, ?_⟩
  intro u v hadj heq
  have hne : u ≠ v := fun h => by subst h; rw [H.loopless] at hadj; exact Bool.false_ne_true hadj
  by_cases huC : u.val < 10
  · by_cases hvC : v.val < 10
    · simp only [col, huC, hvC, ↓reduceIte] at heq
      exact hcolC_prop u v huC hvC hadj heq
    · by_cases hvR : v.val < 14
      · exact hCR u v huC (by omega) hvR hadj heq
      · exact hCI u v huC (by omega) hadj heq
  · by_cases huR : u.val < 14
    · by_cases hvC : v.val < 10
      · exact hCR v u hvC (by omega) huR (by rw [H.symm]; exact hadj) heq.symm
      · by_cases hvR : v.val < 14
        · have hc00 : col r0 = ⟨0, by decide⟩ := by simp [col, show ¬ r0.val < 10 by omega]
          have hc01 : col r1 = ⟨0, by decide⟩ := by simp [col, show ¬ r1.val < 10 by omega]
          have hc02 : col r2 = ⟨1, by decide⟩ := by simp [col, show ¬ r2.val < 10 by omega, hr2.1.2, hr2.2]
          have hc03 : col r3 = ⟨2, by decide⟩ := by simp [col, show ¬ r3.val < 10 by omega, hr3.1.1.2, hr3.1.2, hr3.2]
          rcases hR_mem u (by omega) huR with hu' | hu' | hu' | hu' <;>
          rcases hR_mem v (by omega) hvR with hv' | hv' | hv' | hv' <;>
          rw [hu', hv'] at hadj heq hne
          · exact hne rfl
          · rw [hr01_no] at hadj; exact Bool.false_ne_true hadj
          · rw [hc00, hc02] at heq; exact absurd heq (by decide)
          · rw [hc00, hc03] at heq; exact absurd heq (by decide)
          · rw [H.symm, hr01_no] at hadj; exact Bool.false_ne_true hadj
          · exact hne rfl
          · rw [hc01, hc02] at heq; exact absurd heq (by decide)
          · rw [hc01, hc03] at heq; exact absurd heq (by decide)
          · rw [hc02, hc00] at heq; exact absurd heq (by decide)
          · rw [hc02, hc01] at heq; exact absurd heq (by decide)
          · exact hne rfl
          · rw [hc02, hc03] at heq; exact absurd heq (by decide)
          · rw [hc03, hc00] at heq; exact absurd heq (by decide)
          · rw [hc03, hc01] at heq; exact absurd heq (by decide)
          · rw [hc03, hc02] at heq; exact absurd heq (by decide)
          · exact hne rfl
        · exact hRI u v (by omega) huR (by omega) heq
    · by_cases hvC : v.val < 10
      · exact hCI v u hvC (by omega) (by rw [H.symm]; exact hadj) heq.symm
      · by_cases hvR : v.val < 14
        · exact hRI v u (by omega) hvR (by omega) heq.symm
        · have huc : u.val = 14 ∨ u.val = 15 ∨ u.val = 16 := by omega
          have hvc : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
          have hu_eq : u = ⟨14, lt17_14⟩ ∨ u = ⟨15, lt17_15⟩ ∨ u = ⟨16, lt17_16⟩ := by
            rcases huc with h1 | h1 | h1
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h1))
          have hv_eq : v = ⟨14, lt17_14⟩ ∨ v = ⟨15, lt17_15⟩ ∨ v = ⟨16, lt17_16⟩ := by
            rcases hvc with h2 | h2 | h2
            · exact Or.inl (Fin.ext h2)
            · exact Or.inr (Or.inl (Fin.ext h2))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hu_eq with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl
          · exact hne rfl
          · rw [hi01] at hadj; exact Bool.false_ne_true hadj
          · rw [hi02] at hadj; exact Bool.false_ne_true hadj
          · rw [H.symm, hi01] at hadj; exact Bool.false_ne_true hadj
          · exact hne rfl
          · rw [hi12] at hadj; exact Bool.false_ne_true hadj
          · rw [H.symm, hi02] at hadj; exact Bool.false_ne_true hadj
          · rw [H.symm, hi12] at hadj; exact Bool.false_ne_true hadj
          · exact hne rfl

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
  let H := induce G emb
  obtain ⟨hminH, hI2C5, hdegR, _, heI2R_le, hI2M⟩ :=
    r10_common_facts hind hE1 htrip hemb hK5C5 hi01 hi02 hi12
  have hpart := r10_edge_partition H hK5C5 hi01 hi02 hi12
  have hI2C_split : edgeCountBetween H setI2 setC =
      edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 := by
    unfold edgeCountBetween; rw [← sumFin_add]; apply sumFin_congr; intro u
    cases hi : setI2 u
    · simp
    · simp only [↓reduceIte]; unfold degIn
      have sp := countFin_split setK5 (fun v => setC v && H.adj u v)
      have h1 : countFin (fun v => setK5 v && (setC v && H.adj u v)) = countFin (fun v => setK5 v && H.adj u v) :=
        countFin_congr (fun v => by
          cases hk : setK5 v <;> cases hc : setC v <;> simp
          simp only [setK5, setC, decide_eq_true_eq, decide_eq_false_iff_not] at hk hc; omega)
      have h2 : countFin (fun v => !(setK5 v) && (setC v && H.adj u v)) = countFin (fun v => setC5 v && H.adj u v) :=
        countFin_congr (fun v => by
          cases hk : setK5 v <;> cases hc : setC v <;> cases hc5 : setC5 v <;> simp <;>
            (simp only [setK5, setC, setC5, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at hk hc hc5; omega))
      omega
  have heH' : edgeCount H = 79 := heH
  have heR' : edgeCountOn H setR = 6 := heR
  have heI2C' : edgeCountBetween H setI2 setC = 12 := heI2C
  have h14g : 8 ≤ deg H ⟨14, lt17_14⟩ := hminH ⟨14, lt17_14⟩
  have h15g : 8 ≤ deg H ⟨15, lt17_15⟩ := hminH ⟨15, lt17_15⟩
  have h16g : 8 ≤ deg H ⟨16, lt17_16⟩ := hminH ⟨16, lt17_16⟩
  change edgeCount H = 40 + edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 + edgeCountBetween H setR setC + edgeCountBetween H setI2 setR + edgeCountOn H setR at hpart
  change edgeCountBetween H setI2 setK5 + edgeCountBetween H setI2 setC5 + edgeCountBetween H setI2 setR = deg H ⟨14, lt17_14⟩ + deg H ⟨15, lt17_15⟩ + deg H ⟨16, lt17_16⟩ at hI2M
  change 32 ≤ edgeCountBetween H setR setC + edgeCountBetween H setI2 setR + 2 * edgeCountOn H setR at hdegR
  change edgeCountBetween H setI2 setR ≤ 12 at heI2R_le
  change 5 ≤ edgeCountBetween H setI2 setC5 at hI2C5
  have hI2R_eq : edgeCountBetween H setI2 setR = 12 := by omega
  have heRC_eq : edgeCountBetween H setR setC = 9 := by omega
  have hd14 : deg H ⟨14, lt17_14⟩ = 8 := by omega
  have hd15 : deg H ⟨15, lt17_15⟩ = 8 := by omega
  have hd16 : deg H ⟨16, lt17_16⟩ = 8 := by omega
  have hI2K5_le : edgeCountBetween H setI2 setK5 ≤ 7 := by omega
  obtain ⟨u0, u1, u2, hu0, hu1, hu2, h01, h02, h12, hdu0, hdu1, hdu2, hiso0, hiso1, hiso2⟩ :=
    k5_k1_ge_and_isolated hind hE1 heG htrip hemb he0 hK5C5 hi01 hi02 hi12 hI2K5_le hd14 hd15 hd16
  obtain ⟨colC, hcolC_prop, hc0, hc1, hc2, hcu0, hcu1, hcu2⟩ := k5c5_canonical_colC H hK5C5 hu0 hu1 hu2 h01 h02 h12
  have hfullIR := edgeCountBetween_I2_R_eq_12_full H hI2R_eq
  -- Pick r* ∈ R with degIn H setC r* ≤ 2 (since ∑_{r∈R} deg_C(r) = 9 < 4 * 3 = 12!)
  have hex_rstar : ∃ rs : Fin 17, 10 ≤ rs.val ∧ rs.val < 14 ∧ degIn H setC rs ≤ 2 := by
    by_cases h : ∃ rs : Fin 17, 10 ≤ rs.val ∧ rs.val < 14 ∧ degIn H setC rs ≤ 2
    · exact h
    · exfalso
      have hall : ∀ u : Fin 17, (if setR u then 3 else 0) ≤ (if setR u then degIn H setC u else 0) := by
        intro u; cases hu : setR u
        · simp
        · simp only [↓reduceIte]
          simp only [setR, decide_eq_true_eq, Bool.and_eq_true] at hu
          by_cases hle : degIn H setC u ≤ 2
          · exact False.elim (h ⟨u, hu.1, hu.2, hle⟩)
          · omega
      have hs := sumFin_le_of_le hall
      have h12 : sumFin (fun u : Fin 17 => if setR u then 3 else 0) = 12 := by decide
      unfold edgeCountBetween at heRC_eq; omega
  obtain ⟨rs, hrs1, hrs2, hrs_le⟩ := hex_rstar
  -- Free sets F_w ⊆ Fin 5 (representing colors {3, 4, 5, 6, 7}) for rs and w ∈ {14, 15, 16}
  let free5 : Fin 17 → Fin 5 → Bool := fun x c5 =>
    !((List.finRange 17).any (fun v => decide (v.val < 10) && H.adj x v &&
      (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
  have hfree_sound : ∀ x : Fin 17, ∀ c5 : Fin 5, free5 x c5 = true →
      ∀ v : Fin 17, v.val < 10 → H.adj x v = true → colC v ≠ ⟨c5.val + 3, by omega⟩ := by
    intro x c5 hf v hv hadj heq
    have htrue : (decide (v.val < 10) && H.adj x v && (colC v == ⟨c5.val + 3, by omega⟩)) = true := by
      simp [hv, hadj, heq]
    have hany : (List.finRange 17).any (fun y => decide (y.val < 10) && H.adj x y && (colC y == ⟨c5.val + 3, lt8_add3 c5⟩)) = true := List.any_eq_true.mpr ⟨v, List.mem_finRange v, htrue⟩
    simp [free5, hany] at hf
  have hfree_ge_of_degC : ∀ x : Fin 17, ∀ d : Nat, degIn H setC x ≤ d →
      5 - d ≤ countFin (free5 x) := by
    intro x d hd
    have hcomp := countFin_complement (fun c5 : Fin 5 =>
      (List.finRange 17).any (fun v => decide (v.val < 10) && H.adj x v &&
        (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
    have hused : countFin (fun c5 : Fin 5 =>
        (List.finRange 17).any (fun v => decide (v.val < 10) && H.adj x v &&
          (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤ degIn H setC x := by
      have aux : ∀ l : List (Fin 17),
          countFin (fun c5 : Fin 5 => l.any (fun v => decide (v.val < 10) && H.adj x v &&
            (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤
          (l.filter (fun v => setC v && H.adj x v)).length := by
        intro l; induction l with
        | nil =>
          simp only [List.any_nil, List.filter_nil, List.length_nil]
          have hz := countFin_eq_zero_iff.mpr (fun _ : Fin 5 => rfl); omega
        | cons y ys ih =>
          cases hy : (setC y && H.adj x y)
          · have hy' : (decide (y.val < 10) && H.adj x y) = false := hy
            simp only [List.any_cons, hy', Bool.false_and, Bool.false_or, List.filter_cons,
              hy, Bool.false_eq_true, ↓reduceIte]; exact ih
          · have hy' : (decide (y.val < 10) && H.adj x y) = true := hy
            simp only [List.any_cons, hy', Bool.true_and, List.filter_cons, hy, ↓reduceIte,
              List.length_cons]
            let p0 : Fin 5 → Bool := fun c5 => colC y == ⟨c5.val + 3, lt8_add3 c5⟩
            have hsp := countFin_split p0 (fun c5 => p0 c5 ||
              ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
            have h1 : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                  (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) ≤ 1 := by
              by_cases hge3 : 3 ≤ (colC y).val
              · let t : Fin 5 := ⟨(colC y).val - 3, by have := (colC y).isLt; omega⟩
                have := countFin_le_of_imp (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                  ys.any (fun v => decide (v.val < 10) && H.adj x v && (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))))
                  (fun c5 => c5 == t) (fun c5 hc => by
                    have hp := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc |>.1)
                    have hv : c5.val + 3 = (colC y).val := (congrArg Fin.val hp).symm
                    exact beq_iff_eq.mpr (Fin.ext (by dsimp [t]; omega)))
                rw [countFin_singleton] at this; exact this
              · have hz : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                  ys.any (fun v => decide (v.val < 10) && H.adj x v && (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) = 0 := by
                  apply countFin_eq_zero_iff.mpr; intro c5
                  have : p0 c5 = false := by
                    cases h : p0 c5
                    · rfl
                    · exfalso; have hv := congrArg Fin.val (beq_iff_eq.mp h); dsimp at hv; omega
                  simp [this]
                omega
            have h2 := countFin_le_of_imp (fun c5 : Fin 5 => !(p0 c5) && (p0 c5 ||
              ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))))
              (fun c5 => ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
              (fun c5 hc => by
                cases hp : p0 c5
                · simpa [hp] using hc
                · simp [hp] at hc)
            have hsp' : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                  (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) +
                countFin (fun c5 : Fin 5 => !(p0 c5) && (p0 c5 ||
                ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                  (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) =
                countFin (fun c5 : Fin 5 => p0 c5 ||
                ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                  (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) := hsp
            change countFin (fun c5 : Fin 5 => p0 c5 ||
                ys.any (fun v => decide (v.val < 10) && H.adj x v &&
                  (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤ _
            omega
      have hlen : ((List.finRange 17).filter (fun v => setC v && H.adj x v)).length = degIn H setC x :=
        filter_finRange_len 17 _
      have := aux (List.finRange 17); omega
    dsimp [free5]; omega
  -- Key pigeonhole: |F_14| + |F_15| + |F_16| ≥ 6 (since I2 sends 3 edges to {u0,u1,u2}, ≤ 9 to {3..7}!)
  have hFsum : 6 ≤ countFin (free5 ⟨14, lt17_14⟩) + countFin (free5 ⟨15, lt17_15⟩) +
      countFin (free5 ⟨16, lt17_16⟩) := by
    let restC : Fin 17 → Bool := fun v => setC v && (v != u0) && (v != u1) && (v != u2)
    have hdeg_drop : ∀ w : Fin 17, 5 ≤ countFin (free5 w) + degIn H restC w := by
      intro w
      have hcomp := countFin_complement (fun c5 : Fin 5 =>
        (List.finRange 17).any (fun v => decide (v.val < 10) && H.adj w v &&
          (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
      have hused : countFin (fun c5 : Fin 5 =>
          (List.finRange 17).any (fun v => decide (v.val < 10) && H.adj w v &&
            (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤ degIn H restC w := by
        have aux : ∀ l : List (Fin 17),
            countFin (fun c5 : Fin 5 => l.any (fun v => decide (v.val < 10) && H.adj w v &&
              (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤
            (l.filter (fun v => restC v && H.adj w v)).length := by
          intro l; induction l with
          | nil =>
            simp only [List.any_nil, List.filter_nil, List.length_nil]
            have hz := countFin_eq_zero_iff.mpr (fun _ : Fin 5 => rfl); omega
          | cons y ys ih =>
            by_cases hy012 : y = u0 ∨ y = u1 ∨ y = u2
            · have hnone : ∀ c5 : Fin 5, (colC y == ⟨c5.val + 3, lt8_add3 c5⟩) = false := by
                intro c5; cases h : (colC y == ⟨c5.val + 3, lt8_add3 c5⟩)
                · rfl
                · exfalso; have hv := congrArg Fin.val (beq_iff_eq.mp h)
                  rcases hy012 with rfl | rfl | rfl
                  · rw [hcu0] at hv; dsimp at hv; omega
                  · rw [hcu1] at hv; dsimp at hv; omega
                  · rw [hcu2] at hv; dsimp at hv; omega
              have hcon : countFin (fun c5 : Fin 5 => (y :: ys).any (fun v => decide (v.val < 10) && H.adj w v &&
                    (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) =
                  countFin (fun c5 : Fin 5 => ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                    (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) :=
                countFin_congr (fun c5 => by simp [List.any_cons, hnone c5])
              rw [hcon]
              have hr_f : restC y = false := by
                rcases hy012 with rfl | rfl | rfl <;> simp [restC]
              simp only [List.filter_cons, hr_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ih
            · have hrest_eq : restC y = setC y := by
                have n0 : y ≠ u0 := fun h => hy012 (Or.inl h)
                have n1 : y ≠ u1 := fun h => hy012 (Or.inr (Or.inl h))
                have n2 : y ≠ u2 := fun h => hy012 (Or.inr (Or.inr h))
                simp [restC, bne_iff_ne.mpr n0, bne_iff_ne.mpr n1, bne_iff_ne.mpr n2]
              cases hy : (restC y && H.adj w y)
              · have hy' : (decide (y.val < 10) && H.adj w y) = false := by
                  change (setC y && H.adj w y) = false; rw [← hrest_eq]; exact hy
                simp only [List.any_cons, hy', Bool.false_and, Bool.false_or, List.filter_cons,
                  hy, Bool.false_eq_true, ↓reduceIte]; exact ih
              · have hy' : (decide (y.val < 10) && H.adj w y) = true := by
                  change (setC y && H.adj w y) = true; rw [← hrest_eq]; exact hy
                simp only [List.any_cons, hy', Bool.true_and, List.filter_cons, hy, ↓reduceIte,
                  List.length_cons]
                let p0 : Fin 5 → Bool := fun c5 => colC y == ⟨c5.val + 3, lt8_add3 c5⟩
                have hsp := countFin_split p0 (fun c5 => p0 c5 ||
                  ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                    (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
                have h1 : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                    ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                      (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) ≤ 1 := by
                  by_cases hge3 : 3 ≤ (colC y).val
                  · let t : Fin 5 := ⟨(colC y).val - 3, by have := (colC y).isLt; omega⟩
                    have := countFin_le_of_imp (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                      ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                        (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) (fun c5 => c5 == t) (fun c5 hc => by
                      have hp := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc |>.1)
                      have hv : c5.val + 3 = (colC y).val := (congrArg Fin.val hp).symm
                      exact beq_iff_eq.mpr (Fin.ext (by dsimp [t]; omega)))
                    rw [countFin_singleton] at this; exact this
                  · have hz : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                      ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                        (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) = 0 := by
                      apply countFin_eq_zero_iff.mpr; intro c5
                      have : p0 c5 = false := by
                        cases h : p0 c5
                        · rfl
                        · exfalso; have hv := congrArg Fin.val (beq_iff_eq.mp h); dsimp at hv; omega
                      simp [this]
                    omega
                have h2 := countFin_le_of_imp (fun c5 : Fin 5 => !(p0 c5) && (p0 c5 ||
                  ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                    (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))))
                  (fun c5 => ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                    (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))
                  (fun c5 hc => by
                cases hp : p0 c5
                · simpa [hp] using hc
                · simp [hp] at hc)
                have hsp' : countFin (fun c5 : Fin 5 => p0 c5 && (p0 c5 ||
                    ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                      (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) +
                    countFin (fun c5 : Fin 5 => !(p0 c5) && (p0 c5 ||
                    ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                      (colC v == ⟨c5.val + 3, lt8_add3 c5⟩)))) =
                    countFin (fun c5 : Fin 5 => p0 c5 ||
                    ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                      (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) := hsp
                change countFin (fun c5 : Fin 5 => p0 c5 ||
                    ys.any (fun v => decide (v.val < 10) && H.adj w v &&
                      (colC v == ⟨c5.val + 3, lt8_add3 c5⟩))) ≤ _
                omega
        have hlen : ((List.finRange 17).filter (fun v => restC v && H.adj w v)).length = degIn H restC w := filter_finRange_len 17 _
        exact Nat.le_trans (aux (List.finRange 17)) (Nat.le_of_eq hlen)
      dsimp [free5]; omega
    have hrest_sum : edgeCountBetween H setI2 restC + 3 = edgeCountBetween H setI2 setC := by
      have hsp := degIn_symm_sum H setI2 restC
      have hspC := degIn_symm_sum H setI2 setC
      have hdiff : sumFin (fun u : Fin 17 => if setC u then degIn H setI2 u else 0) =
          sumFin (fun u : Fin 17 => if restC u then degIn H setI2 u else 0) +
          degIn H setI2 u0 + degIn H setI2 u1 + degIn H setI2 u2 := by
        have e0 := sumFin_erase_masked setC (degIn H setI2) u0 (by simp [setC, (by omega : u0.val < 10)])
        have e1 := sumFin_erase_masked (fun u => setC u && (u != u0)) (degIn H setI2) u1
          (by simp [setC, (by omega : u1.val < 10), bne_iff_ne.mpr h01.symm])
        have e2 := sumFin_erase_masked (fun u => setC u && (u != u0) && (u != u1)) (degIn H setI2) u2
          (by simp [setC, (by omega : u2.val < 10), bne_iff_ne.mpr h02.symm, bne_iff_ne.mpr h12.symm])
        change sumFin (fun u => if restC u then degIn H setI2 u else 0) + degIn H setI2 u2 = _ at e2
        omega
      unfold edgeCountBetween; rw [hsp, hspC, hdiff, hdu0, hdu1, hdu2]
    have hd_sum : degIn H restC ⟨14, lt17_14⟩ + degIn H restC ⟨15, lt17_15⟩ + degIn H restC ⟨16, lt17_16⟩ =
        edgeCountBetween H setI2 restC := by
      unfold edgeCountBetween
      have e16 := sumFin_erase_masked setI2 (degIn H restC) ⟨16, lt17_16⟩ (by decide)
      have e15 := sumFin_erase_masked (fun u : Fin 17 => setI2 u && (u != ⟨16, lt17_16⟩)) (degIn H restC) ⟨15, lt17_15⟩ (by decide)
      have e14 := sumFin_erase_masked (fun u : Fin 17 => setI2 u && (u != ⟨16, lt17_16⟩) && (u != ⟨15, lt17_15⟩)) (degIn H restC) ⟨14, lt17_14⟩ (by decide)
      have hz : sumFin (fun u : Fin 17 => if setI2 u && (u != ⟨16, lt17_16⟩) && (u != ⟨15, lt17_15⟩) && (u != ⟨14, lt17_14⟩) then degIn H restC u else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero 17
        · intro u
          have hf : (setI2 u && (u != ⟨16, lt17_16⟩) && (u != ⟨15, lt17_15⟩) && (u != ⟨14, lt17_14⟩)) = false := by
            by_cases h14 : 14 ≤ u.val
            · have huc : u.val = 14 ∨ u.val = 15 ∨ u.val = 16 := by omega
              rcases huc with h | h | h
              · rw [show u = ⟨14, lt17_14⟩ from Fin.ext h]; decide
              · rw [show u = ⟨15, lt17_15⟩ from Fin.ext h]; decide
              · rw [show u = ⟨16, lt17_16⟩ from Fin.ext h]; decide
            · simp [setI2, h14]
          rw [hf]; rfl
      rw [hz, Nat.zero_add] at e14
      rw [← e16, ← e15, ← e14]
    have f14 := hdeg_drop ⟨14, lt17_14⟩
    have f15 := hdeg_drop ⟨15, lt17_15⟩
    have f16 := hdeg_drop ⟨16, lt17_16⟩
    omega
  -- Cleanly build the coloring using our exact 12>9 pigeonhole via direct canonical colC:
  -- Wait: extract exact colC u0=0, u1=1, u2=2 cleanly by checking colC's values below!
  have hdegC_w : ∀ w : Fin 17, 14 ≤ w.val → degIn H setC w = 4 := by
    intro w hw
    have hd8 : deg H w = 8 := by
      have hwc : w.val = 14 ∨ w.val = 15 ∨ w.val = 16 := by omega
      rcases hwc with h | h | h
      · rw [show w = ⟨14, lt17_14⟩ from Fin.ext h]; exact hd14
      · rw [show w = ⟨15, lt17_15⟩ from Fin.ext h]; exact hd15
      · rw [show w = ⟨16, lt17_16⟩ from Fin.ext h]; exact hd16
    have hR4 : degIn H setR w = 4 := by
      have hc : countFin (fun v => setR v && H.adj w v) = countFin setR :=
        countFin_congr (fun v => by
          cases hv : setR v
          · simp
          · simp only [setR, decide_eq_true_eq, Bool.and_eq_true] at hv
            simp [hfullIR w v hw hv.1 hv.2])
      rw [degIn, hc]; decide
    have hI0 : degIn H setI2 w = 0 := by
      apply countFin_eq_zero_iff.mpr; intro v
      by_cases hv : 14 ≤ v.val
      · simp only [setI2, hv, decide_true, Bool.true_and]
        have hwc : w.val = 14 ∨ w.val = 15 ∨ w.val = 16 := by omega
        have hvc : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
        have hw_eq : w = ⟨14, lt17_14⟩ ∨ w = ⟨15, lt17_15⟩ ∨ w = ⟨16, lt17_16⟩ := by
          rcases hwc with h1 | h1 | h1
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext h1))
        have hv_eq : v = ⟨14, lt17_14⟩ ∨ v = ⟨15, lt17_15⟩ ∨ v = ⟨16, lt17_16⟩ := by
          rcases hvc with h2 | h2 | h2
          · exact Or.inl (Fin.ext h2)
          · exact Or.inr (Or.inl (Fin.ext h2))
          · exact Or.inr (Or.inr (Fin.ext h2))
        rcases hw_eq with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl
        · exact H.loopless _
        · exact hi01
        · exact hi02
        · rw [H.symm]; exact hi01
        · exact H.loopless _
        · exact hi12
        · rw [H.symm]; exact hi02
        · rw [H.symm]; exact hi12
        · exact H.loopless _
      · simp [setI2, hv]
    have := deg_split_CRI H w; omega
  have hFrs_ge : 3 ≤ countFin (free5 rs) := hfree_ge_of_degC rs 2 hrs_le
  have hF14_ge : 1 ≤ countFin (free5 ⟨14, lt17_14⟩) := hfree_ge_of_degC _ 4 (Nat.le_of_eq (hdegC_w ⟨14, lt17_14⟩ (by decide)))
  have hF15_ge : 1 ≤ countFin (free5 ⟨15, lt17_15⟩) := hfree_ge_of_degC _ 4 (Nat.le_of_eq (hdegC_w ⟨15, lt17_15⟩ (by decide)))
  have hF16_ge : 1 ≤ countFin (free5 ⟨16, lt17_16⟩) := hfree_ge_of_degC _ 4 (Nat.le_of_eq (hdegC_w ⟨16, lt17_16⟩ (by decide)))
  -- Extract (cr, c14, c15, c16) with cr ∉ {c14, c15, c16}:
  have hex_good : ∃ (cr c14 c15 c16 : Fin 5),
      free5 rs cr = true ∧ free5 ⟨14, lt17_14⟩ c14 = true ∧
      free5 ⟨15, lt17_15⟩ c15 = true ∧ free5 ⟨16, lt17_16⟩ c16 = true ∧
      cr ≠ c14 ∧ cr ≠ c15 ∧ cr ≠ c16 := by
    obtain ⟨c14a, hc14a⟩ := exists_of_countFin_pos (by omega : 0 < countFin (free5 ⟨14, lt17_14⟩))
    obtain ⟨c15a, hc15a⟩ := exists_of_countFin_pos (by omega : 0 < countFin (free5 ⟨15, lt17_15⟩))
    obtain ⟨c16a, hc16a⟩ := exists_of_countFin_pos (by omega : 0 < countFin (free5 ⟨16, lt17_16⟩))
    by_cases hhit : ∃ cr : Fin 5, free5 rs cr = true ∧ cr ≠ c14a ∧ cr ≠ c15a ∧ cr ≠ c16a
    · obtain ⟨cr, hcr, n1, n2, n3⟩ := hhit
      exact ⟨cr, c14a, c15a, c16a, hcr, hc14a, hc15a, hc16a, n1, n2, n3⟩
    · -- All 3+ colors of free5 rs lie in {c14a, c15a, c16a}, so free5 rs = {c14a, c15a, c16a} (distinct!)
      have hsub : ∀ c : Fin 5, free5 rs c = true → c = c14a ∨ c = c15a ∨ c = c16a := by
        intro c hc
        by_cases h1 : c = c14a
        · exact Or.inl h1
        · by_cases h2 : c = c15a
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : c = c16a
            · exact Or.inr (Or.inr h3)
            · exact False.elim (hhit ⟨c, hc, h1, h2, h3⟩)
      have hbig : ∃ w ∈ ([⟨14, lt17_14⟩, ⟨15, lt17_15⟩, ⟨16, lt17_16⟩] : List (Fin 17)),
          2 ≤ countFin (free5 w) := by
        by_cases h1 : 2 ≤ countFin (free5 ⟨14, lt17_14⟩)
        · exact ⟨⟨14, lt17_14⟩, by simp, h1⟩
        · by_cases h2 : 2 ≤ countFin (free5 ⟨15, lt17_15⟩)
          · exact ⟨⟨15, lt17_15⟩, by simp, h2⟩
          · exact ⟨⟨16, lt17_16⟩, by simp, by omega⟩
      have hle_pair : ∀ (p : Fin 5 → Bool) (x y : Fin 5),
          (∀ z : Fin 5, p z = true → z = x ∨ z = y) → countFin p ≤ 2 := by
        intro p x y hxy
        have hle := countFin_le_of_imp p (fun z => (z == x) || (z == y))
          (fun z hz => by rcases hxy z hz with rfl | rfl <;> simp)
        have hsp := countFin_split (fun z : Fin 5 => z == x) (fun z => (z == x) || (z == y))
        have l1 := countFin_le_of_imp (fun z : Fin 5 => (z == x) && ((z == x) || (z == y)))
          (fun z => z == x) (fun z h => (Bool.and_eq_true _ _).mp h |>.1)
        have l2 := countFin_le_of_imp (fun z : Fin 5 => !(z == x) && ((z == x) || (z == y)))
          (fun z => z == y) (fun z h => by
            cases h1' : (z == x) <;> cases h2' : (z == y) <;> simp [h1', h2'] at h ⊢)
        rw [countFin_singleton] at l1 l2; omega
      have hsub_ne : ∀ (a b c : Fin 5), (∀ x : Fin 5, free5 rs x = true → x = a ∨ x = b ∨ x = c) →
          free5 rs a = true ∧ free5 rs b = true ∧ free5 rs c = true ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        intro a b c hs
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases h : free5 rs a
          · exfalso; have := hle_pair (free5 rs) b c (fun z hz => by
              rcases hs z hz with rfl | rfl | rfl
              · rw [h] at hz; exact absurd hz (by decide)
              · exact Or.inl rfl
              · exact Or.inr rfl); omega
          · rfl
        · cases h : free5 rs b
          · exfalso; have := hle_pair (free5 rs) a c (fun z hz => by
              rcases hs z hz with rfl | rfl | rfl
              · exact Or.inl rfl
              · rw [h] at hz; exact absurd hz (by decide)
              · exact Or.inr rfl); omega
          · rfl
        · cases h : free5 rs c
          · exfalso; have := hle_pair (free5 rs) a b (fun z hz => by
              rcases hs z hz with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · rw [h] at hz; exact absurd hz (by decide)); omega
          · rfl
        · intro h; subst h; have := hle_pair (free5 rs) a c (fun z hz => by
            rcases hs z hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr rfl); omega
        · intro h; subst h; have := hle_pair (free5 rs) a b (fun z hz => by
            rcases hs z hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inl rfl); omega
        · intro h; subst h; have := hle_pair (free5 rs) a b (fun z hz => by
            rcases hs z hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl); omega
      obtain ⟨hr14, hr15, hr16, n45, n46, n56⟩ := hsub_ne c14a c15a c16a hsub
      obtain ⟨wbig, hmem, hge2⟩ := hbig
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have er := countFin_erase (free5 ⟨14, lt17_14⟩) c14a hc14a
        obtain ⟨c14b, hc14b⟩ := exists_of_countFin_pos (by omega : 0 < countFin (fun x => free5 ⟨14, lt17_14⟩ x && (x != c14a)))
        have ⟨hf14b, hne14⟩ := (Bool.and_eq_true _ _).mp hc14b
        have hne14' : c14a ≠ c14b := (bne_iff_ne.mp hne14).symm
        exact ⟨c14a, c14b, c15a, c16a, hr14, hf14b, hc15a, hc16a, hne14', n45, n46⟩
      · have er := countFin_erase (free5 ⟨15, lt17_15⟩) c15a hc15a
        obtain ⟨c15b, hc15b⟩ := exists_of_countFin_pos (by omega : 0 < countFin (fun x => free5 ⟨15, lt17_15⟩ x && (x != c15a)))
        have ⟨hf15b, hne15⟩ := (Bool.and_eq_true _ _).mp hc15b
        have hne15' : c15a ≠ c15b := (bne_iff_ne.mp hne15).symm
        exact ⟨c15a, c14a, c15b, c16a, hr15, hc14a, hf15b, hc16a, n45.symm, hne15', n56⟩
      · have er := countFin_erase (free5 ⟨16, lt17_16⟩) c16a hc16a
        obtain ⟨c16b, hc16b⟩ := exists_of_countFin_pos (by omega : 0 < countFin (fun x => free5 ⟨16, lt17_16⟩ x && (x != c16a)))
        have ⟨hf16b, hne16⟩ := (Bool.and_eq_true _ _).mp hc16b
        have hne16' : c16a ≠ c16b := (bne_iff_ne.mp hne16).symm
        exact ⟨c16a, c14a, c15a, c16b, hr16, hc14a, hc15a, hf16b, n46.symm, n56.symm, hne16'⟩
  obtain ⟨cr, c14, c15, c16, hfr, hf14, hf15, hf16, hnr4, hnr5, hnr6⟩ := hex_good
  -- Pick remaining 3 vertices of R \ {rs}
  let remR : Fin 17 → Bool := fun v => setR v && (v != rs)
  have hcntR : countFin remR = 3 := by
    have h4 : countFin setR = 4 := by decide
    have e := countFin_erase setR rs (by simp [setR, hrs1, hrs2])
    change countFin remR + 1 = _ at e; omega
  obtain ⟨r0, hr0, c0⟩ := pick_from_countFin_pos (p := remR) (by omega)
  obtain ⟨r1, hr1, c1⟩ := pick_from_countFin_pos (p := fun x => remR x && (x != r0)) (by omega)
  obtain ⟨r2, hr2, _⟩ := pick_from_countFin_pos (p := fun x => remR x && (x != r0) && (x != r1)) (by omega)
  simp only [remR, Bool.and_eq_true, bne_iff_ne, setR, decide_eq_true_eq] at hr0 hr1 hr2
  have hR_mem : ∀ v : Fin 17, 10 ≤ v.val → v.val < 14 → v = rs ∨ v = r0 ∨ v = r1 ∨ v = r2 := by
    intro v hv1 hv2
    by_cases hs : v = rs
    · exact Or.inl hs
    · by_cases h0' : v = r0
      · exact Or.inr (Or.inl h0')
      · by_cases h1' : v = r1
        · exact Or.inr (Or.inr (Or.inl h1'))
        · by_cases h2' : v = r2
          · exact Or.inr (Or.inr (Or.inr h2'))
          · exfalso
            have hv' : (setR v && (v != rs) && (v != r0) && (v != r1)) = true := by
              simp [setR, hv1, hv2, bne_iff_ne.mpr hs, bne_iff_ne.mpr h0', bne_iff_ne.mpr h1']
            have hr2' : (setR r2 && (r2 != rs) && (r2 != r0) && (r2 != r1)) = true := by
              simp [setR, hr2.1.1.1.1, hr2.1.1.1.2, bne_iff_ne.mpr hr2.1.1.2,
                bne_iff_ne.mpr hr2.1.2, bne_iff_ne.mpr hr2.2]
            have := countFin_ge_2 (p := fun x => setR x && (x != rs) && (x != r0) && (x != r1)) h2' hv' hr2'; omega
  let col : Fin 17 → Fin 8 := fun v =>
    if v.val < 10 then colC v
    else if v = rs then ⟨cr.val + 3, by omega⟩
    else if v = r0 then ⟨0, by decide⟩
    else if v = r1 then ⟨1, by decide⟩
    else if v = r2 then ⟨2, by decide⟩
    else if v.val = 14 then ⟨c14.val + 3, by omega⟩
    else if v.val = 15 then ⟨c15.val + 3, by omega⟩
    else ⟨c16.val + 3, by omega⟩
  refine ⟨col, ?_⟩
  intro u v hadj heq
  have hne : u ≠ v := fun h => by subst h; rw [H.loopless] at hadj; exact Bool.false_ne_true hadj
  have hCR : ∀ a b : Fin 17, a.val < 10 → 10 ≤ b.val → b.val < 14 →
      H.adj a b = true → col a ≠ col b := by
    intro a b ha hb1 hb2 hab heq'
    have hca : col a = colC a := by simp [col, ha]
    rw [hca] at heq'
    rcases hR_mem b hb1 hb2 with hb' | hb' | hb' | hb'
    · subst hb'
      have hcb : col b = ⟨cr.val + 3, by omega⟩ := by simp [col, show ¬ b.val < 10 by omega]
      rw [hcb] at heq'
      exact hfree_sound b cr hfr a ha (by rw [H.symm]; exact hab) heq'
    · subst hb'
      have hcb : col b = ⟨0, by decide⟩ := by simp [col, show ¬ b.val < 10 by omega, hr0.2]
      rw [hcb] at heq'
      rw [hc0 a ha heq', hiso0 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · subst hb'
      have hcb : col b = ⟨1, by decide⟩ := by simp [col, show ¬ b.val < 10 by omega, hr1.1.2, hr1.2]
      rw [hcb] at heq'
      rw [hc1 a ha heq', hiso1 b hb1 hb2] at hab; exact Bool.false_ne_true hab
    · subst hb'
      have hcb : col b = ⟨2, by decide⟩ := by simp [col, show ¬ b.val < 10 by omega, hr2.1.1.2, hr2.1.2, hr2.2]
      rw [hcb] at heq'
      rw [hc2 a ha heq', hiso2 b hb1 hb2] at hab; exact Bool.false_ne_true hab
  have hCI : ∀ a b : Fin 17, a.val < 10 → 14 ≤ b.val → H.adj a b = true → col a ≠ col b := by
    intro a b ha hb hab heq'
    have hca : col a = colC a := by simp [col, ha]
    rw [hca] at heq'
    have bns : b ≠ rs := fun h => by rw [h] at hb; omega
    have bn0 : b ≠ r0 := fun h => by rw [h] at hb; omega
    have bn1 : b ≠ r1 := fun h => by rw [h] at hb; omega
    have bn2 : b ≠ r2 := fun h => by rw [h] at hb; omega
    have hba : H.adj b a = true := by rw [H.symm]; exact hab
    have hbc : b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
    rcases hbc with h | h | h
    · have hcb : col b = ⟨c14.val + 3, by omega⟩ := by simp [col, bns, bn0, bn1, bn2, h]
      rw [hcb] at heq'; rw [show b = ⟨14, lt17_14⟩ from Fin.ext h] at hba
      exact hfree_sound ⟨14, lt17_14⟩ c14 hf14 a ha hba heq'
    · have hcb : col b = ⟨c15.val + 3, by omega⟩ := by simp [col, bns, bn0, bn1, bn2, h]
      rw [hcb] at heq'; rw [show b = ⟨15, lt17_15⟩ from Fin.ext h] at hba
      exact hfree_sound ⟨15, lt17_15⟩ c15 hf15 a ha hba heq'
    · have hcb : col b = ⟨c16.val + 3, by omega⟩ := by simp [col, bns, bn0, bn1, bn2, h]
      rw [hcb] at heq'; rw [show b = ⟨16, lt17_16⟩ from Fin.ext h] at hba
      exact hfree_sound ⟨16, lt17_16⟩ c16 hf16 a ha hba heq'
  have hRI : ∀ a b : Fin 17, 10 ≤ a.val → a.val < 14 → 14 ≤ b.val → col a ≠ col b := by
    intro a b ha1 ha2 hb heq'
    have bns : b ≠ rs := fun h => by rw [h] at hb; omega
    have bn0 : b ≠ r0 := fun h => by rw [h] at hb; omega
    have bn1 : b ≠ r1 := fun h => by rw [h] at hb; omega
    have bn2 : b ≠ r2 := fun h => by rw [h] at hb; omega
    have hbc : b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
    have hcs : col rs = ⟨cr.val + 3, by omega⟩ := by simp [col, show ¬ rs.val < 10 by omega]
    have hc0' : col r0 = ⟨0, by decide⟩ := by simp [col, show ¬ r0.val < 10 by omega, hr0.2]
    have hc1' : col r1 = ⟨1, by decide⟩ := by simp [col, show ¬ r1.val < 10 by omega, hr1.1.2, hr1.2]
    have hc2' : col r2 = ⟨2, by decide⟩ := by simp [col, show ¬ r2.val < 10 by omega, hr2.1.1.2, hr2.1.2, hr2.2]
    have hcb : (b.val = 14 ∧ col b = ⟨c14.val + 3, by omega⟩) ∨
        (b.val = 15 ∧ col b = ⟨c15.val + 3, by omega⟩) ∨
        (b.val = 16 ∧ col b = ⟨c16.val + 3, by omega⟩) := by
      rcases hbc with h | h | h
      · exact Or.inl ⟨h, by simp [col, bns, bn0, bn1, bn2, h]⟩
      · exact Or.inr (Or.inl ⟨h, by simp [col, bns, bn0, bn1, bn2, h]⟩)
      · exact Or.inr (Or.inr ⟨h, by simp [col, bns, bn0, bn1, bn2, h]⟩)
    rcases hR_mem a ha1 ha2 with ha' | ha' | ha' | ha' <;>
      rcases hcb with ⟨_, hcbv⟩ | ⟨_, hcbv⟩ | ⟨_, hcbv⟩ <;>
      (rw [ha', hcbv] at heq';
       first | (rw [hcs] at heq'; have hv := congrArg Fin.val heq'; dsimp at hv;
                first | exact hnr4 (Fin.ext (by omega)) | exact hnr5 (Fin.ext (by omega)) | exact hnr6 (Fin.ext (by omega)))
             | (rw [hc0'] at heq'; have hv := congrArg Fin.val heq'; dsimp at hv; omega)
             | (rw [hc1'] at heq'; have hv := congrArg Fin.val heq'; dsimp at hv; omega)
             | (rw [hc2'] at heq'; have hv := congrArg Fin.val heq'; dsimp at hv; omega))
  by_cases huC : u.val < 10
  · by_cases hvC : v.val < 10
    · simp only [col, huC, hvC, ↓reduceIte] at heq
      exact hcolC_prop u v huC hvC hadj heq
    · by_cases hvR : v.val < 14
      · exact hCR u v huC (by omega) hvR hadj heq
      · exact hCI u v huC (by omega) hadj heq
  · by_cases huR : u.val < 14
    · by_cases hvC : v.val < 10
      · exact hCR v u hvC (by omega) huR (by rw [H.symm]; exact hadj) heq.symm
      · by_cases hvR : v.val < 14
        · have hcs : col rs = ⟨cr.val + 3, by omega⟩ := by simp [col, show ¬ rs.val < 10 by omega]
          have hc0' : col r0 = ⟨0, by decide⟩ := by simp [col, show ¬ r0.val < 10 by omega, hr0.2]
          have hc1' : col r1 = ⟨1, by decide⟩ := by simp [col, show ¬ r1.val < 10 by omega, hr1.1.2, hr1.2]
          have hc2' : col r2 = ⟨2, by decide⟩ := by simp [col, show ¬ r2.val < 10 by omega, hr2.1.1.2, hr2.1.2, hr2.2]
          rcases hR_mem u (by omega) huR with hu' | hu' | hu' | hu' <;>
          rcases hR_mem v (by omega) hvR with hv' | hv' | hv' | hv' <;>
          rw [hu', hv'] at heq hne
          · exact hne rfl
          · rw [hcs, hc0'] at heq; have := congrArg Fin.val heq; dsimp at this; omega
          · rw [hcs, hc1'] at heq; have := congrArg Fin.val heq; dsimp at this; omega
          · rw [hcs, hc2'] at heq; have := congrArg Fin.val heq; dsimp at this; omega
          · rw [hc0', hcs] at heq; have := congrArg Fin.val heq; dsimp at this; omega
          · exact hne rfl
          · rw [hc0', hc1'] at heq; exact absurd heq (by decide)
          · rw [hc0', hc2'] at heq; exact absurd heq (by decide)
          · rw [hc1', hcs] at heq; have := congrArg Fin.val heq; dsimp at this; omega
          · rw [hc1', hc0'] at heq; exact absurd heq (by decide)
          · exact hne rfl
          · rw [hc1', hc2'] at heq; exact absurd heq (by decide)
          · rw [hc2', hcs] at heq; have := congrArg Fin.val heq; dsimp at this; omega
          · rw [hc2', hc0'] at heq; exact absurd heq (by decide)
          · rw [hc2', hc1'] at heq; exact absurd heq (by decide)
          · exact hne rfl
        · exact hRI u v (by omega) huR (by omega) heq
    · by_cases hvC : v.val < 10
      · exact hCI v u hvC (by omega) (by rw [H.symm]; exact hadj) heq.symm
      · by_cases hvR : v.val < 14
        · exact hRI v u (by omega) hvR (by omega) heq.symm
        · have huc : u.val = 14 ∨ u.val = 15 ∨ u.val = 16 := by omega
          have hvc : v.val = 14 ∨ v.val = 15 ∨ v.val = 16 := by omega
          have hu_eq : u = ⟨14, lt17_14⟩ ∨ u = ⟨15, lt17_15⟩ ∨ u = ⟨16, lt17_16⟩ := by
            rcases huc with h1 | h1 | h1
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h1))
          have hv_eq : v = ⟨14, lt17_14⟩ ∨ v = ⟨15, lt17_15⟩ ∨ v = ⟨16, lt17_16⟩ := by
            rcases hvc with h2 | h2 | h2
            · exact Or.inl (Fin.ext h2)
            · exact Or.inr (Or.inl (Fin.ext h2))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hu_eq with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl
          · exact hne rfl
          · rw [hi01] at hadj; exact Bool.false_ne_true hadj
          · rw [hi02] at hadj; exact Bool.false_ne_true hadj
          · rw [H.symm, hi01] at hadj; exact Bool.false_ne_true hadj
          · exact hne rfl
          · rw [hi12] at hadj; exact Bool.false_ne_true hadj
          · rw [H.symm, hi02] at hadj; exact Bool.false_ne_true hadj
          · rw [H.symm, hi12] at hadj; exact Bool.false_ne_true hadj
          · exact hne rfl

end C27bEarthMoonN20
