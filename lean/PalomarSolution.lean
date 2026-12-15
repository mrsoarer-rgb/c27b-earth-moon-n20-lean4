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

end C27bEarthMoonN20
