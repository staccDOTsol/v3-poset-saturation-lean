/-
  Machine-checked linear lower bound improvement for the induced saturation
  number of the posets V_3 and Lambda_3:

    n + 2 <= sat*(n, V_3) = sat*(n, Lambda_3) <= 2n   for all n >= 2,

  and sat*(n, V_3) >= 2n whenever empty in F (exact for all n >= 1).

  Standalone Lean 4.37.1 proof (-DautoImplicit=false, zero imports, zero Mathlib,
  zero Std, zero sorry, zero native_decide; standard axioms only:
  propext, Classical.choice, Quot.sound).

  The poset V_3 has 4 elements {a, b, c, d} with a < b, a < c, a < d and
  {b, c, d} pairwise incomparable (an antichain A_3). Lambda_3 is its order dual.

  Prior art:
  - Ferrara, Kay, Kramer, Martin, Reiniger, Smith, Sullivan (2017, arXiv:1701.03010):
    sat*(n, V_3) >= log2(n) and upper bound sat*(n, V_3) <= 2n.
  - Freschi, Piga, Sharifzadeh, Treglown (2022/2023, arXiv:2207.03974):
    sat*(n, V_3) >= 2*sqrt(n).
  - Brownlie and Jaffe (July 2025, arXiv:2507.08353v2, "The Induced Saturation
    Number for V_3 is Linear"):
    sat*(n, V_3) >= n / 2 (and sat*(n, Lambda_3) >= n / 2).

  This proof improves the lower bound from n / 2 to n + 2 for all n >= 2
  (strictly greater than 2x improvement: n + 2 vs n / 2), and proves exact
  tightness 2n whenever empty belongs to F:
  1. Upper bound (twoChainsFam_v3_sat): two chains disjoint outside {empty, [n]}
     form a V_3-saturated family of size 2n for all n >= 1.
  2. empty in F (empty_mem_v3Sat_ge_2n): F \ {empty} is A_3-free, hence covered
     by two chains C_1, C_2 (two_chains_of_a3Free). Extending C_1 to ch_1 and
     taking ch_2 = {empty, [n]} union (F \ ch_1) forces every covering step in
     both chains to have gap size 1, giving |F| >= (n+1) + (n+1) - 2 = 2n.
  3. empty not in F (no_empty_v3Sat_ge_n_add_2):
     - Build a covering chain [n] = X_0 > X_1 > ... > X_k = S down to an
       inclusion-minimal set S in F (Lemma 3 of arXiv:2507.08353v2), recording
       Z_i with Z_i \ X_{t+1} = {i} (and Q_i, R_i when |X_t \ X_{t+1}| >= 2).
     - For each j in S, let F_j = {W in F : S \ W = {j}} (nonempty by Lemma 5
       of arXiv:2507.08353v2). Whenever F_j meets Zset, choose i_j minimizing the
       gap level t* = lv(i_j). Not both Q_{i_j}, R_{i_j} can contain S (else
       {S, Q_{i_j}, R_{i_j}, X_{t*+1}} is a V_3 in F!), so at least one W_j lies
       in F_j and escapes Zset (by minimality of t* and i_j in W_j) and Chain.
     - Thus S, Zset, and {W_j : j in S} are n + 1 distinct sets in F; plus an
       extra set (X_t if any gap has size >= 2; a second set outside Chain from
       Lemma 5 if all gaps have size 1 and |S| >= 2; or two sets of an A_3
       outside Chain if all gaps have size 1 and |S| = 1) yields |F| >= n + 2.
  4. Order duality (sat_Lambda3_ge_n_add_2): complement maps V_3-saturated
     families bijectively to Lambda_3-saturated families of the same size.

  Main theorems:
  - V3Exact.isV3_gives_embedding (0 axioms)
  - V3Exact.isLambda3_gives_embedding (0 axioms)
  - V3Exact.twoChainsFam_v3_sat
  - V3Exact.empty_mem_v3Sat_ge_2n
  - V3Exact.no_empty_v3Sat_ge_n_add_2
  - V3Exact.sat_V3_ge_n_add_2
  - V3Exact.sat_V3_n1
  - V3Exact.sat_Lambda3_ge_n_add_2

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace V3Exact

-- Section 0: Small Init-only List.Nodup helpers
-- ============================================================================

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih has⟩
    intro hm
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    exact han (hinj x a heq ▸ hx)

theorem nodup_filter_ok {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p a
    · exact ih has
    · exact List.nodup_cons.mpr ⟨fun hm => han (List.mem_filter.mp hm).1, ih has⟩

theorem nodup_erase_ok {α : Type} [BEq α] [LawfulBEq α] (a : α) {l : List α} (hnd : l.Nodup) :
    (l.erase a).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hxn, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons]
    by_cases hxa : x == a
    · simp [hxa]; exact hxs
    · simp [hxa]
      exact ⟨fun hm => hxn (List.mem_of_mem_erase hm), ih hxs⟩

theorem length_erase_pos {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  have h1 := List.length_erase_of_mem h
  have h2 : 0 < l.length := List.length_pos_of_mem h
  omega

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => han (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih has hsub'
    have hlen := length_erase_pos ha
    simp only [List.length_cons]
    omega

theorem nodup_singleton {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

theorem ne_of_mem_erase_nd {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (hnd : l.Nodup) (h : a ∈ l.erase b) : a ≠ b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    have ⟨hxn, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons] at h
    by_cases hxb : x == b
    · simp [hxb] at h
      intro e; subst e
      exact hxn ((eq_of_beq hxb) ▸ h)
    · simp [hxb] at h
      cases h with
      | inl e => subst e; exact fun eq => hxb (beq_iff_eq.mpr eq)
      | inr hm => exact ih hxs hm

theorem length_map_le_of_sub {α β : Type} [DecidableEq β] (f : α → β)
    {l1 : List α} {l2 : List β}
    (hnd : l1.Nodup) (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y)
    (hsub : ∀ x ∈ l1, f x ∈ l2) : l1.length ≤ l2.length := by
  have hndm : (l1.map f).Nodup := by
    clear hsub
    induction l1 with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hm
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
      exact han (hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq ▸ hx)
  have hsubm : ∀ y ∈ l1.map f, y ∈ l2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hsub x hx
  have h := length_le_of_subset_nodup hndm hsubm
  rw [List.length_map] at h
  exact h

theorem nodup_append_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    intro hm
    cases List.mem_append.mp hm with
    | inl h => exact han h
    | inr h => exact hd a (List.mem_cons_self ..) h

-- ============================================================================
-- Section 1: Subsets of [n], cardinality, order relations, and posets V, Vhat
-- ============================================================================

abbrev SetN (n : Nat) := Fin n → Bool

def sEmpty (n : Nat) : SetN n := fun _ => false
def sFull (n : Nat) : SetN n := fun _ => true
def sCompl {n : Nat} (A : SetN n) : SetN n := fun k => Bool.not (A k)
def sUnion {n : Nat} (A B : SetN n) : SetN n := fun k => A k || B k
def sInter {n : Nat} (A B : SetN n) : SetN n := fun k => A k && B k
def sInsert {n : Nat} (A : SetN n) (i : Fin n) : SetN n := fun k => if k = i then true else A k
def sErase {n : Nat} (A : SetN n) (i : Fin n) : SetN n := fun k => if k = i then false else A k

def sub {n : Nat} (A B : SetN n) : Prop := ∀ k : Fin n, A k = true → B k = true
def ssub {n : Nat} (A B : SetN n) : Prop := sub A B ∧ A ≠ B
def comp {n : Nat} (A B : SetN n) : Prop := sub A B ∨ sub B A
def inc {n : Nat} (A B : SetN n) : Prop := ¬ sub A B ∧ ¬ sub B A
def diffSingle {n : Nat} (A B : SetN n) (i : Fin n) : Prop :=
  A i = true ∧ B i = false ∧ ∀ k : Fin n, A k = true → k ≠ i → B k = true

theorem sExt {n : Nat} {A B : SetN n} (h : ∀ k, A k = B k) : A = B := funext h

-- Decidable equality on SetN n (finite domain Fin n)
instance setNDecEq {n : Nat} : DecidableEq (SetN n) := fun A B =>
  if h : ∀ k : Fin n, A k = B k then isTrue (sExt h)
  else isFalse (fun heq => h (fun _ => heq ▸ rfl))

theorem sub_refl {n : Nat} (A : SetN n) : sub A A := fun _ h => h
theorem sub_trans {n : Nat} {A B C : SetN n} (h1 : sub A B) (h2 : sub B C) : sub A C :=
  fun k hk => h2 k (h1 k hk)

theorem sub_antisymm {n : Nat} {A B : SetN n} (h1 : sub A B) (h2 : sub B A) : A = B := by
  apply sExt; intro k
  cases hA : A k <;> cases hB : B k
  · rfl
  · have := h2 k hB; rw [hA] at this; cases this
  · have := h1 k hA; rw [hB] at this; cases this
  · rfl

theorem eq_or_ssub_of_sub {n : Nat} {A B : SetN n} (h : sub A B) : A = B ∨ ssub A B := by
  by_cases heq : A = B
  · exact Or.inl heq
  · exact Or.inr ⟨h, heq⟩

theorem ssub_trans {n : Nat} {A B C : SetN n} (h1 : ssub A B) (h2 : ssub B C) : ssub A C :=
  ⟨sub_trans h1.1 h2.1, fun heq => h1.2 (sub_antisymm h1.1 (heq ▸ h2.1))⟩

theorem ssub_of_ssub_of_sub {n : Nat} {A B C : SetN n} (h1 : ssub A B) (h2 : sub B C) : ssub A C :=
  ⟨sub_trans h1.1 h2, fun heq => h1.2 (sub_antisymm h1.1 (heq ▸ h2))⟩

theorem ssub_of_sub_of_ssub {n : Nat} {A B C : SetN n} (h1 : sub A B) (h2 : ssub B C) : ssub A C :=
  ⟨sub_trans h1 h2.1, fun heq => h2.2 (sub_antisymm h2.1 (heq ▸ h1))⟩

theorem ssub_irrefl {n : Nat} (A : SetN n) : ¬ ssub A A := fun h => h.2 rfl
theorem ssub_asymm {n : Nat} {A B : SetN n} (h1 : ssub A B) (h2 : ssub B A) : False :=
  h1.2 (sub_antisymm h1.1 h2.1)

theorem inc_symm {n : Nat} {A B : SetN n} (h : inc A B) : inc B A := ⟨h.2, h.1⟩
theorem inc_ne {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ B := fun heq => h.1 (heq ▸ sub_refl A)
theorem comp_symm {n : Nat} {A B : SetN n} (h : comp A B) : comp B A := h.symm
theorem comp_refl {n : Nat} (A : SetN n) : comp A A := Or.inl (sub_refl A)

theorem trichotomy {n : Nat} (A B : SetN n) :
    A = B ∨ ssub A B ∨ ssub B A ∨ inc A B := by
  by_cases h1 : sub A B
  · by_cases h2 : sub B A
    · exact Or.inl (sub_antisymm h1 h2)
    · exact Or.inr (Or.inl ⟨h1, fun heq => h2 (heq ▸ sub_refl A)⟩)
  · by_cases h2 : sub B A
    · exact Or.inr (Or.inr (Or.inl ⟨h2, fun heq => h1 (heq ▸ sub_refl A)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

theorem inc_or_comp {n : Nat} (A B : SetN n) : comp A B ∨ inc A B := by
  by_cases h1 : sub A B
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : sub B A
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨h1, h2⟩

theorem not_sub_exists {n : Nat} {A B : SetN n} (h : ¬ sub A B) :
    ∃ k : Fin n, A k = true ∧ B k = false := by
  by_cases hex : ∃ k : Fin n, A k = true ∧ B k = false
  · exact hex
  · exfalso; apply h; intro k hk
    cases hB : B k
    · exact False.elim (hex ⟨k, hk, hB⟩)
    · rfl

theorem ssub_exists {n : Nat} {A B : SetN n} (h : ssub A B) :
    ∃ k : Fin n, A k = false ∧ B k = true := by
  obtain ⟨k, hBk, hAk⟩ := not_sub_exists (fun hBA => h.2 (sub_antisymm h.1 hBA))
  exact ⟨k, hAk, hBk⟩

theorem sub_empty {n : Nat} (A : SetN n) : sub (sEmpty n) A := fun _ hk => nomatch hk
theorem sub_full {n : Nat} (A : SetN n) : sub A (sFull n) := fun _ _ => rfl
theorem ne_empty_of_inc {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ sEmpty n :=
  fun heq => h.1 (heq ▸ sub_empty B)
theorem ne_full_of_inc {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ sFull n :=
  fun heq => h.2 (heq ▸ sub_full B)
theorem ne_empty_of_true {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) : A ≠ sEmpty n := by
  intro heq; rw [heq] at h; cases h
theorem ne_full_of_false {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) : A ≠ sFull n := by
  intro heq; rw [heq] at h; cases h

theorem empty_ne_full {n : Nat} (hn : 1 ≤ n) : sEmpty n ≠ sFull n := by
  intro heq
  have h := congrFun heq ⟨0, hn⟩
  cases h

theorem diffSingle_ne {n : Nat} {A B : SetN n} {i : Fin n} (h : diffSingle A B i) : A ≠ B := by
  intro heq; have h1 := h.1; rw [heq, h.2.1] at h1; cases h1

theorem diffSingle_inj {n : Nat} {A B : SetN n} {i j : Fin n}
    (h1 : diffSingle A B i) (h2 : diffSingle A B j) : i = j := by
  by_cases heq : i = j
  · exact heq
  · exfalso
    have hBi := h2.2.2 i h1.1 heq
    rw [h1.2.1] at hBi; cases hBi

theorem diffSingle_inc_of_ne {n : Nat} {U W1 W2 : SetN n} {x1 x2 : Fin n}
    (h1 : diffSingle U W1 x1) (h2 : diffSingle U W2 x2) (hne : x1 ≠ x2) : inc W1 W2 := by
  constructor
  · intro hs
    have hx2 := h1.2.2 x2 h2.1 hne.symm
    have := hs x2 hx2
    rw [h2.2.1] at this; cases this
  · intro hs
    have hx1 := h2.2.2 x1 h1.1 hne
    have := hs x1 hx1
    rw [h1.2.1] at this; cases this

theorem diffSingle_of_inc_sub_insert {n : Nat} {A B : SetN n} {i : Fin n}
    (hinc : inc A B) (hsub : sub A (sInsert B i)) : diffSingle A B i := by
  refine ⟨?_, ?_, ?_⟩
  · cases hAi : A i
    · exfalso; apply hinc.1; intro k hk
      have := hsub k hk
      by_cases hki : k = i
      · rw [hki, hAi] at hk; cases hk
      · simp [sInsert, hki] at this; exact this
    · rfl
  · cases hBi : B i
    · rfl
    · exfalso; apply hinc.1; intro k hk
      have := hsub k hk
      by_cases hki : k = i
      · rw [hki]; exact hBi
      · simp [sInsert, hki] at this; exact this
  · intro k hk hne
    have := hsub k hk
    simp [sInsert, hne] at this; exact this

theorem diffSingle_of_inc_erase_sub {n : Nat} {A B : SetN n} {i : Fin n}
    (hinc : inc A B) (hsub : sub (sErase A i) B) : diffSingle A B i := by
  refine ⟨?_, ?_, ?_⟩
  · cases hAi : A i
    · exfalso; apply hinc.1; intro k hk
      apply hsub k
      by_cases hki : k = i
      · rw [hki, hAi] at hk; cases hk
      · simp [sErase, hki]; exact hk
    · rfl
  · cases hBi : B i
    · rfl
    · exfalso; apply hinc.1; intro k hk
      by_cases hki : k = i
      · rw [hki]; exact hBi
      · apply hsub k; simp [sErase, hki]; exact hk
  · intro k hk hne
    apply hsub k; simp [sErase, hne]; exact hk

theorem sub_insert_self {n : Nat} (A : SetN n) (i : Fin n) : sub A (sInsert A i) := by
  intro k hk; by_cases hki : k = i <;> simp [sInsert, hki, hk]

theorem sub_erase_self {n : Nat} (A : SetN n) (i : Fin n) : sub (sErase A i) A := by
  intro k hk; by_cases hki : k = i
  · simp [sErase, hki] at hk
  · simp [sErase, hki] at hk; exact hk

theorem ssub_insert {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) :
    ssub A (sInsert A i) := by
  refine ⟨sub_insert_self A i, fun heq => ?_⟩
  have := congrFun heq i; simp [sInsert, h] at this

theorem ssub_erase {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    ssub (sErase A i) A := by
  refine ⟨sub_erase_self A i, fun heq => ?_⟩
  have := congrFun heq i; simp [sErase, h] at this

theorem sub_insert_of_sub {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub A B) (h2 : B i = true) : sub (sInsert A i) B := by
  intro k hk
  by_cases hki : k = i
  · rw [hki]; exact h2
  · simp [sInsert, hki] at hk; exact h1 k hk

theorem sub_of_sub_insert_false {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub A (sInsert B i)) (h2 : A i = false) : sub A B := by
  intro k hk
  have := h1 k hk
  by_cases hki : k = i
  · rw [hki, h2] at hk; cases hk
  · simp [sInsert, hki] at this; exact this

theorem sub_of_erase_sub_true {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub (sErase A i) B) (h2 : B i = true) : sub A B := by
  intro k hk
  by_cases hki : k = i
  · rw [hki]; exact h2
  · apply h1 k; simp [sErase, hki]; exact hk

theorem sub_erase_of_sub_false {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub A B) (h2 : A i = false) : sub A (sErase B i) := by
  intro k hk
  by_cases hki : k = i
  · rw [hki, h2] at hk; cases hk
  · simp [sErase, hki]; exact h1 k hk

theorem ssub_insert_of_ssub_ne {n : Nat} {A B : SetN n} {i : Fin n}
    (hsub : sub A B) (_hAi : A i = false) (hBi : B i = true)
    (hne : ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i) : ssub (sInsert A i) B := by
  refine ⟨sub_insert_of_sub hsub hBi, ?_⟩
  obtain ⟨j, hAj, hBj, hji⟩ := hne
  intro heq
  have := congrFun heq j
  simp [sInsert, hji, hAj, hBj] at this

theorem ssub_erase_of_ssub_ne {n : Nat} {A B : SetN n} {i : Fin n}
    (hsub : sub A B) (hAi : A i = false) (_hBi : B i = true)
    (hne : ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i) : ssub A (sErase B i) := by
  refine ⟨sub_erase_of_sub_false hsub hAi, ?_⟩
  obtain ⟨j, hAj, hBj, hji⟩ := hne
  intro heq
  have := congrFun heq j
  simp [sErase, hji, hAj, hBj] at this

theorem gap_eq_single_or_two {n : Nat} {A B : SetN n} {i : Fin n}
    (hsub : sub A B) (_hAi : A i = false) (hBi : B i = true) :
    B = sInsert A i ∨ ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i := by
  by_cases h : ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i
  · exact Or.inr h
  · left
    apply sExt; intro k
    by_cases hki : k = i
    · rw [hki]; simp [sInsert, hBi]
    · simp only [sInsert, hki, ite_false]
      cases hAk : A k <;> cases hBk : B k
      · rfl
      · exact False.elim (h ⟨k, hAk, hBk, hki⟩)
      · have := hsub k hAk; rw [hBk] at this; cases this
      · rfl

abbrev sCard {n : Nat} (A : SetN n) : Nat := (List.finRange n).countP (fun k => A k)

theorem sCard_le_n {n : Nat} (A : SetN n) : sCard A ≤ n := by
  have h := List.countP_le_length (p := fun k : Fin n => A k) (l := List.finRange n)
  simpa [List.length_finRange] using h

theorem sCard_empty (n : Nat) : sCard (sEmpty n) = 0 := by
  unfold sCard sEmpty
  simp

theorem sCard_full (n : Nat) : sCard (sFull n) = n := by
  unfold sCard sFull
  simp [List.length_finRange]

theorem sCard_eq_zero_iff {n : Nat} {A : SetN n} : sCard A = 0 ↔ A = sEmpty n := by
  constructor
  · intro h
    apply sExt; intro k
    have hz := List.countP_eq_zero.mp h k (List.mem_finRange k)
    cases hAk : A k
    · rfl
    · simp [hAk] at hz
  · intro h; rw [h]; exact sCard_empty n

theorem sCard_pos_of_true {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    0 < sCard A := by
  apply Nat.pos_of_ne_zero
  intro hz
  have := sCard_eq_zero_iff.mp hz
  rw [this] at h; cases h

theorem countP_mono {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a
    · simp; omega
    · simp; omega
    · have := h a (List.mem_cons_self ..) hp; rw [hq] at this; cases this
    · simp; omega

theorem countP_lt {α : Type} {p q : α → Bool} {l : List α} {w : α}
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hw : w ∈ l) (hpw : p w = false) (hqw : q w = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => cases hw
  | cons a as ih =>
    simp only [List.countP_cons]
    cases List.mem_cons.mp hw with
    | inl heq =>
      subst heq
      have hle := countP_mono (fun x hx => h x (List.mem_cons_of_mem w hx))
      simp [hpw, hqw]; omega
    | inr hmem =>
      have hlt := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hmem
      cases hp : p a <;> cases hq : q a
      · simp; omega
      · simp; omega
      · have := h a (List.mem_cons_self ..) hp; rw [hq] at this; cases this
      · simp; omega

theorem sCard_le_of_sub {n : Nat} {A B : SetN n} (h : sub A B) : sCard A ≤ sCard B :=
  countP_mono (fun k _ hk => h k hk)

theorem sCard_lt_of_ssub {n : Nat} {A B : SetN n} (h : ssub A B) : sCard A < sCard B := by
  obtain ⟨w, hAw, hBw⟩ := ssub_exists h
  exact countP_lt (fun k _ hk => h.1 k hk) (List.mem_finRange w) hAw hBw

theorem countP_update_true {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {w : α}
    (hnd : l.Nodup) (hw : w ∈ l) (hpw : p w = false) :
    l.countP (fun x => if x = w then true else p x) = l.countP p + 1 := by
  induction l with
  | nil => cases hw
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    cases List.mem_cons.mp hw with
    | inl heq =>
      subst heq
      have hsame : as.countP (fun x => if x = w then true else p x) = as.countP p := by
        apply List.countP_congr
        intro x hx
        have hne : x ≠ w := fun h => han (h ▸ hx)
        simp [hne]
      rw [hsame]; simp [hpw]
    | inr hmem =>
      have hne : a ≠ w := fun h => han (h ▸ hmem)
      have ih' := ih has hmem
      have hcongr : (if a = w then true else p a) = p a := by simp [hne]
      rw [hcongr, ih']
      cases p a <;> simp <;> omega

theorem sCard_insert {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) :
    sCard (sInsert A i) = sCard A + 1 :=
  countP_update_true (List.nodup_finRange n) (List.mem_finRange i) h

theorem sCard_erase {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    sCard (sErase A i) + 1 = sCard A := by
  have heq : sInsert (sErase A i) i = A := by
    apply sExt; intro k; by_cases hki : k = i
    · rw [hki]; simp [sInsert, h]
    · simp [sInsert, sErase, hki]
  have hfi : sErase A i i = false := by simp [sErase]
  have hc := sCard_insert hfi
  rw [heq] at hc
  exact hc.symm

theorem memList_length_eq_sCard {n : Nat} (A : SetN n) :
    ((List.finRange n).filter (fun k => A k)).length = sCard A :=
  List.countP_eq_length_filter .. |>.symm

theorem complList_length {n : Nat} (A : SetN n) :
    ((List.finRange n).filter (fun k => Bool.not (A k))).length + sCard A = n := by
  have hpart : ∀ (l : List (Fin n)),
      l.countP (fun k => Bool.not (A k)) + l.countP (fun k => A k) = l.length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons, List.length_cons]
      cases A a <;> simp <;> omega
  have h := hpart (List.finRange n)
  rw [List.length_finRange, List.countP_eq_length_filter] at h
  exact h

theorem diffList_length {n : Nat} {A B : SetN n} (h : sub B A) :
    ((List.finRange n).filter (fun k => A k && Bool.not (B k))).length + sCard B = sCard A := by
  have hpart : ∀ (l : List (Fin n)),
      l.countP (fun k => A k && Bool.not (B k)) + l.countP (fun k => B k) =
      l.countP (fun k => A k) := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons]
      cases hA : A a <;> cases hB : B a
      · simp; omega
      · have := h a hB; rw [hA] at this; cases this
      · simp; omega
      · simp; omega
  have hp := hpart (List.finRange n)
  rw [List.countP_eq_length_filter] at hp
  exact hp

-- Complement duality helper
theorem sCompl_invol {n : Nat} (A : SetN n) : sCompl (sCompl A) = A := by
  apply sExt; intro k; simp [sCompl]

theorem sCompl_inj {n : Nat} {A B : SetN n} (h : sCompl A = sCompl B) : A = B := by
  rw [← sCompl_invol A, ← sCompl_invol B, h]

theorem sub_sCompl_iff {n : Nat} {A B : SetN n} : sub (sCompl B) (sCompl A) ↔ sub A B := by
  constructor
  · intro h k hk
    cases hB : B k
    · have := h k (by simp [sCompl, hB]); simp [sCompl, hk] at this
    · rfl
  · intro h k hk
    cases hA : A k
    · simp [sCompl, hA]
    · have := h k hA; simp [sCompl, this] at hk

theorem ssub_sCompl_iff {n : Nat} {A B : SetN n} : ssub (sCompl B) (sCompl A) ↔ ssub A B :=
  ⟨fun ⟨hs, hn⟩ => ⟨sub_sCompl_iff.mp hs, fun e => hn (by rw [e])⟩,
   fun ⟨hs, hn⟩ => ⟨sub_sCompl_iff.mpr hs, fun e => hn (sCompl_inj e).symm⟩⟩

theorem inc_sCompl_iff {n : Nat} {A B : SetN n} : inc (sCompl B) (sCompl A) ↔ inc A B :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun hs => h1 (sub_sCompl_iff.mpr hs), fun hs => h2 (sub_sCompl_iff.mpr hs)⟩,
   fun ⟨h1, h2⟩ => ⟨fun hs => h1 (sub_sCompl_iff.mp hs), fun hs => h2 (sub_sCompl_iff.mp hs)⟩⟩


-- Section 3: Chain / minimal / covering helpers on finite lists of sets
-- ============================================================================

theorem exists_minimal_below {n : Nat} {L : List (SetN n)} {X : SetN n} (hX : X ∈ L) :
    ∃ M ∈ L, sub M X ∧ ∀ Y ∈ L, ¬ ssub Y M := by
  suffices h : ∀ k : Nat, ∀ A ∈ L, sCard A ≤ k →
      ∃ M ∈ L, sub M A ∧ ∀ Y ∈ L, ¬ ssub Y M by
    exact h (sCard X) X hX (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro A hA hle
    refine ⟨A, hA, sub_refl A, fun Y _ hss => ?_⟩
    have := sCard_lt_of_ssub hss
    omega
  | succ k ih =>
    intro A hA hle
    by_cases hmin : ∀ Y ∈ L, ¬ ssub Y A
    · exact ⟨A, hA, sub_refl A, hmin⟩
    · have hex : ∃ Y ∈ L, ssub Y A := by
        by_cases hh : ∃ Y ∈ L, ssub Y A
        · exact hh
        · exfalso; apply hmin; intro Y hY hss; exact hh ⟨Y, hY, hss⟩
      obtain ⟨Y, hY, hss⟩ := hex
      have hlt := sCard_lt_of_ssub hss
      obtain ⟨M, hM, hMY, hMmin⟩ := ih Y hY (by omega)
      exact ⟨M, hM, sub_trans hMY hss.1, hMmin⟩

theorem exists_maximal_above {n : Nat} {L : List (SetN n)} {X : SetN n} (hX : X ∈ L) :
    ∃ M ∈ L, sub X M ∧ ∀ Y ∈ L, ¬ ssub M Y := by
  suffices h : ∀ k : Nat, ∀ A ∈ L, n - sCard A ≤ k →
      ∃ M ∈ L, sub A M ∧ ∀ Y ∈ L, ¬ ssub M Y by
    exact h (n - sCard X) X hX (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro A hA hle
    refine ⟨A, hA, sub_refl A, fun Y _ hss => ?_⟩
    have h1 := sCard_lt_of_ssub hss
    have h2 := sCard_le_n Y
    omega
  | succ k ih =>
    intro A hA hle
    by_cases hmax : ∀ Y ∈ L, ¬ ssub A Y
    · exact ⟨A, hA, sub_refl A, hmax⟩
    · have hex : ∃ Y ∈ L, ssub A Y := by
        by_cases hh : ∃ Y ∈ L, ssub A Y
        · exact hh
        · exfalso; apply hmax; intro Y hY hss; exact hh ⟨Y, hY, hss⟩
      obtain ⟨Y, hY, hss⟩ := hex
      have h1 := sCard_lt_of_ssub hss
      have h2 := sCard_le_n Y
      obtain ⟨M, hM, hYM, hMmax⟩ := ih Y hY (by omega)
      exact ⟨M, hM, sub_trans hss.1 hYM, hMmax⟩

theorem exists_covered_by {n : Nat} {L : List (SetN n)} {C E : SetN n}
    (hE : E ∈ L) (hss : ssub E C) :
    ∃ B ∈ L, sub E B ∧ ssub B C ∧ ∀ D ∈ L, sub B D → sub D C → D = B ∨ D = C := by
  suffices h : ∀ k : Nat, ∀ B ∈ L, ssub B C → sCard C - sCard B ≤ k →
      ∃ B' ∈ L, sub B B' ∧ ssub B' C ∧ ∀ D ∈ L, sub B' D → sub D C → D = B' ∨ D = C by
    exact h (sCard C - sCard E) E hE hss (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro B hB hBC hle
    have := sCard_lt_of_ssub hBC; omega
  | succ k ih =>
    intro B hB hBC hle
    by_cases hcov : ∀ D ∈ L, sub B D → sub D C → D = B ∨ D = C
    · exact ⟨B, hB, sub_refl B, hBC, hcov⟩
    · have hex : ∃ D ∈ L, ssub B D ∧ ssub D C := by
        by_cases hh : ∃ D ∈ L, ssub B D ∧ ssub D C
        · exact hh
        · exfalso; apply hcov; intro D hD hBD hDC
          cases eq_or_ssub_of_sub hBD with
          | inl e => exact Or.inl e.symm
          | inr s1 =>
            cases eq_or_ssub_of_sub hDC with
            | inl e => exact Or.inr e
            | inr s2 => exact False.elim (hh ⟨D, hD, s1, s2⟩)
      obtain ⟨D, hD, hBD, hDC⟩ := hex
      have h1 := sCard_lt_of_ssub hBD
      have h2 := sCard_lt_of_ssub hDC
      obtain ⟨B', hB', hDB', hB'C, hB'cov⟩ := ih D hD hDC (by omega)
      exact ⟨B', hB', sub_trans hBD.1 hDB', hB'C, hB'cov⟩

theorem exists_covering_above {n : Nat} {L : List (SetN n)} {C E : SetN n}
    (hE : E ∈ L) (hss : ssub C E) :
    ∃ B ∈ L, ssub C B ∧ sub B E ∧ ∀ D ∈ L, sub C D → sub D B → D = C ∨ D = B := by
  suffices h : ∀ k : Nat, ∀ B ∈ L, ssub C B → sCard B - sCard C ≤ k →
      ∃ B' ∈ L, ssub C B' ∧ sub B' B ∧ ∀ D ∈ L, sub C D → sub D B' → D = C ∨ D = B' by
    exact h (sCard E - sCard C) E hE hss (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro B hB hCB hle
    have := sCard_lt_of_ssub hCB; omega
  | succ k ih =>
    intro B hB hCB hle
    by_cases hcov : ∀ D ∈ L, sub C D → sub D B → D = C ∨ D = B
    · exact ⟨B, hB, hCB, sub_refl B, hcov⟩
    · have hex : ∃ D ∈ L, ssub C D ∧ ssub D B := by
        by_cases hh : ∃ D ∈ L, ssub C D ∧ ssub D B
        · exact hh
        · exfalso; apply hcov; intro D hD hCD hDB
          cases eq_or_ssub_of_sub hCD with
          | inl e => exact Or.inl e.symm
          | inr s1 =>
            cases eq_or_ssub_of_sub hDB with
            | inl e => exact Or.inr e
            | inr s2 => exact False.elim (hh ⟨D, hD, s1, s2⟩)
      obtain ⟨D, hD, hCD, hDB⟩ := hex
      have h1 := sCard_lt_of_ssub hCD
      have h2 := sCard_lt_of_ssub hDB
      obtain ⟨B', hB', hCB', hB'D, hB'cov⟩ := ih D hD hCD (by omega)
      exact ⟨B', hB', hCB', sub_trans hB'D hDB.1, hB'cov⟩

-- ============================================================================
-- Section 6: Width-2 Dilworth (two chains of no A3)
-- ============================================================================

def IsA3Free {n : Nat} (L : List (SetN n)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ¬ (inc a b ∧ inc b c ∧ inc a c)

def IsChain {n : Nat} (L : List (SetN n)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, comp a b

-- Walk in the incomparability graph on L (lists vertices excluding start; ends at target):
-- Walk L u v len means there is a sequence u = x_0, x_1, ..., x_len = v in L with inc x_i x_{i+1}.
inductive IncWalk {n : Nat} (L : List (SetN n)) : SetN n → SetN n → Nat → Prop
  | nil {u : SetN n} (hu : u ∈ L) : IncWalk L u u 0
  | cons {u w v : SetN n} {k : Nat} (hu : u ∈ L) (hw : w ∈ L) (hinc : inc u w)
      (hrest : IncWalk L w v k) : IncWalk L u v (k + 1)

theorem incWalk_mem_left {n : Nat} {L : List (SetN n)} {u v : SetN n} {k : Nat}
    (h : IncWalk L u v k) : u ∈ L := by
  cases h with | nil hu => exact hu | cons hu _ _ _ => exact hu

theorem incWalk_mem_right {n : Nat} {L : List (SetN n)} {u v : SetN n} {k : Nat}
    (h : IncWalk L u v k) : v ∈ L := by
  induction h with | nil hu => exact hu | cons _ _ _ _ ih => exact ih

theorem incWalk_append {n : Nat} {L : List (SetN n)} {u v w : SetN n} {k1 k2 : Nat}
    (h1 : IncWalk L u v k1) (h2 : IncWalk L v w k2) : IncWalk L u w (k1 + k2) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hu hmid hinc _ ih =>
    have := IncWalk.cons hu hmid hinc (ih h2)
    simpa [Nat.succ_add] using this

theorem incWalk_rev {n : Nat} {L : List (SetN n)} {u v : SetN n} {k : Nat}
    (h : IncWalk L u v k) : IncWalk L v u k := by
  induction h with
  | nil hu => exact IncWalk.nil hu
  | @cons u w v k hu hw hinc _ ih =>
    have := incWalk_append ih (IncWalk.cons hw hu (inc_symm hinc) (IncWalk.nil hu))
    exact this

-- Rotate / index-based closed odd walk representation:
-- `w : Nat → SetN n` with period m (w (i + m) = w i), all in L, inc (w i) (w (i + 1)).
def OddClosedWalk {n : Nat} (L : List (SetN n)) (m : Nat) : Prop :=
  m % 2 = 1 ∧ ∃ w : Nat → SetN n,
    (∀ i, w i ∈ L) ∧ (∀ i, w (i + m) = w i) ∧ (∀ i, inc (w i) (w (i + 1)))

theorem no_oddClosedWalk_of_a3Free {n : Nat} {L : List (SetN n)} (ha3 : IsA3Free L) :
    ∀ m : Nat, ¬ OddClosedWalk L m := by
  suffices h : ∀ k : Nat, ∀ m : Nat, m ≤ k → ¬ OddClosedWalk L m by
    intro m; exact h m m (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro m hle ⟨hodd, _⟩; omega
  | succ k ih =>
    intro m hle hw
    obtain ⟨hodd, w, hmem, hper, hstep⟩ := hw
    by_cases h1 : m = 1
    · subst h1
      have h0 := hstep 0; rw [show 0 + 1 = 0 + 1 from rfl, hper 0] at h0
      exact inc_ne h0 rfl
    · by_cases h3 : m = 3
      · subst h3
        have s0 := hstep 0
        have s1 := hstep 1
        have s2 := hstep 2
        have e3 : w 3 = w 0 := hper 0
        rw [e3] at s2
        exact ha3 (w 0) (hmem 0) (w 1) (hmem 1) (w 2) (hmem 2) ⟨s0, s1, inc_symm s2⟩
      · have hm5 : 5 ≤ m := by omega
        -- Helper: period mod m
        have wmod : ∀ i, w (i % m) = w i := by
          intro i
          have haux : ∀ q r, w (q * m + r) = w r := by
            intro q; induction q with
            | zero => intro r; simp
            | succ q ihq =>
              intro r
              have heq : (q + 1) * m + r = (q * m + r) + m := by
                rw [Nat.succ_mul]; omega
              rw [heq, hper, ihq]
          have hdiv := (Nat.div_add_mod i m).symm
          have hmul : m * (i / m) = (i / m) * m := Nat.mul_comm _ _
          have := haux (i / m) (i % m)
          rw [← hmul, ← hdiv] at this
          exact this.symm
        -- For every i, w i and w (i + 2) are comparable and distinct!
        have hcomp2 : ∀ i, comp (w i) (w (i + 2)) := by
          intro i
          cases inc_or_comp (w i) (w (i + 2)) with
          | inl hc => exact hc
          | inr hi =>
            exfalso
            exact ha3 (w i) (hmem i) (w (i + 1)) (hmem (i + 1)) (w (i + 2)) (hmem (i + 2))
              ⟨hstep i, hstep (i + 1), hi⟩
        have hne2 : ∀ i, w i ≠ w (i + 2) := by
          intro i heq
          -- Shortcut closed walk of length m - 2 starting at i + 2!
          let m' := m - 2
          have hm'_pos : 3 ≤ m' := by omega
          let w' : Nat → SetN n := fun t => w (i + 2 + t % m')
          apply ih m' (by omega)
          refine ⟨by omega, w', fun t => hmem _, ?_, ?_⟩
          · intro t; simp only [w', Nat.add_mod_right]
          · intro t
            have ht : t % m' < m' := Nat.mod_lt _ (by omega)
            by_cases hlast : t % m' + 1 = m'
            · have hnext : (t + 1) % m' = 0 := by
                have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                rw [h1', hlast, Nat.mod_self]
              simp only [w', hnext, Nat.add_zero]
              have hidx : i + 2 + t % m' + 1 = i + m := by omega
              have hs := hstep (i + 2 + t % m')
              rw [hidx, hper i, heq] at hs
              exact hs
            · have hnext : (t + 1) % m' = t % m' + 1 := by
                have hlt : t % m' + 1 < m' := by omega
                have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                rw [h1', Nat.mod_eq_of_lt hlt]
              simp only [w', hnext]
              have hidx : i + 2 + (t % m' + 1) = (i + 2 + t % m') + 1 := by omega
              rw [hidx]; exact hstep _
        -- For every i, w i and w (i + 3) are comparable and distinct!
        have hcomp3 : ∀ i, comp (w i) (w (i + 3)) := by
          intro i
          cases inc_or_comp (w i) (w (i + 3)) with
          | inl hc => exact hc
          | inr hi =>
            exfalso
            let m' := m - 2
            have hm'_pos : 3 ≤ m' := by omega
            let w' : Nat → SetN n := fun t => w (i + 3 + t % m')
            apply ih m' (by omega)
            refine ⟨by omega, w', fun t => hmem _, ?_, ?_⟩
            · intro t; simp only [w', Nat.add_mod_right]
            · intro t
              have ht : t % m' < m' := Nat.mod_lt _ (by omega)
              by_cases hlast : t % m' + 1 = m'
              · have hnext : (t + 1) % m' = 0 := by
                  have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                  rw [h1', hlast, Nat.mod_self]
                simp only [w', hnext, Nat.add_zero]
                have hidx : i + 3 + t % m' = i + m := by omega
                rw [hidx, hper i]; exact hi
              · have hnext : (t + 1) % m' = t % m' + 1 := by
                  have hlt : t % m' + 1 < m' := by omega
                  have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                  rw [h1', Nat.mod_eq_of_lt hlt]
                simp only [w', hnext]
                have hidx : i + 3 + (t % m' + 1) = (i + 3 + t % m') + 1 := by omega
                rw [hidx]; exact hstep _
        have hne3 : ∀ i, w i ≠ w (i + 3) := by
          intro i heq
          have s0 := hstep i
          have s1 := hstep (i + 1)
          have s2 := hstep (i + 2)
          rw [show i + 2 + 1 = i + 3 by omega, ← heq] at s2
          exact ha3 (w i) (hmem i) (w (i + 1)) (hmem (i + 1)) (w (i + 2)) (hmem (i + 2))
            ⟨s0, s1, inc_symm s2⟩
        have hss2_step : ∀ (u : Nat → SetN n),
            (∀ i, inc (u i) (u (i + 1))) →
            (∀ i, comp (u i) (u (i + 2))) → (∀ i, u i ≠ u (i + 2)) →
            (∀ i, comp (u i) (u (i + 3))) → (∀ i, u i ≠ u (i + 3)) →
            (∀ i, ssub (u i) (u (i + 2)) → ssub (u (i + 1)) (u (i + 3))) := by
          intro u hst hc2 hn2 hc3 hn3 i hss
          have h03 : ssub (u i) (u (i + 3)) := by
            cases hc3 i with
            | inl h => exact ⟨h, hn3 i⟩
            | inr h =>
              exfalso
              have := sub_trans h hss.1
              exact (hst (i + 2)).2 this
          cases hc2 (i + 1) with
          | inl h => exact ⟨h, hn2 (i + 1)⟩
          | inr h =>
            exfalso
            have h' : sub (u (i + 3)) (u (i + 1)) := by simpa [Nat.add_assoc] using h
            have := sub_trans h03.1 h'
            exact (hst i).1 this
        have hcontra : ∀ (u : Nat → SetN n),
            (∀ i, u (i + m) = u i) →
            (∀ i, inc (u i) (u (i + 1))) →
            (∀ i, comp (u i) (u (i + 2))) → (∀ i, u i ≠ u (i + 2)) →
            (∀ i, comp (u i) (u (i + 3))) → (∀ i, u i ≠ u (i + 3)) →
            ssub (u 0) (u 2) → False := by
          intro u hup hst hc2 hn2 hc3 hn3 h02
          have hall : ∀ t : Nat, ssub (u t) (u (t + 2)) := by
            intro t; induction t with
            | zero => exact h02
            | succ t iht => exact hss2_step u hst hc2 hn2 hc3 hn3 t iht
          have hchain : ∀ r : Nat, ssub (u 0) (u (2 * (r + 1))) := by
            intro r; induction r with
            | zero => simpa using h02
            | succ r ihr =>
              exact ssub_trans ihr (by simpa [Nat.mul_succ, Nat.add_assoc] using hall (2 * (r + 1)))
          have hm1 := hchain (m / 2 - 1)
          have hidx : 2 * (m / 2 - 1 + 1) = m - 1 := by omega
          rw [hidx] at hm1
          have hs := hst (m - 1)
          rw [show m - 1 + 1 = 0 + m by omega, hup 0] at hs
          exact hs.2 hm1.1
        cases hcomp2 0 with
        | inl h => exact hcontra w hper hstep hcomp2 hne2 hcomp3 hne3 ⟨h, hne2 0⟩
        | inr h =>
          -- Reverse walk!
          let wr : Nat → SetN n := fun i => w (m + 2 - i % m)
          have hwr_per : ∀ i, wr (i + m) = wr i := fun i => by simp only [wr, Nat.add_mod_right]
          have hwr_step : ∀ i, inc (wr i) (wr (i + 1)) := by
            intro i
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            by_cases hlast : i % m + 1 = m
            · have hnext : (i + 1) % m = 0 := by
                have h1' : (i + 1) % m = (i % m + 1) % m := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
                rw [h1', hlast, Nat.mod_self]
              simp only [wr, hnext, Nat.sub_zero]
              have e1 : w (m + 2 - i % m) = w 3 := by
                have hsub : m + 2 - i % m = 3 := by omega
                rw [hsub]
              have e2 : w (m + 2) = w 2 := by rw [show m + 2 = 2 + m by omega, hper]
              rw [e1, e2]; exact inc_symm (hstep 2)
            · have hnext : (i + 1) % m = i % m + 1 := by
                have hlt : i % m + 1 < m := by omega
                have h1' : (i + 1) % m = (i % m + 1) % m := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
                rw [h1', Nat.mod_eq_of_lt hlt]
              simp only [wr, hnext]
              have hsub : m + 2 - i % m = (m + 2 - (i % m + 1)) + 1 := by omega
              rw [hsub]; exact inc_symm (hstep _)
          have hwr_add : ∀ i d, d < m → wr (i + d) = w (2 * m + 2 - i % m - d) := by
            intro i d hd
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            simp only [wr]
            by_cases hle' : i % m + d < m
            · have hmod' : (i + d) % m = i % m + d := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hle']
              rw [hmod']
              have h1' : 2 * m + 2 - i % m - d = (m + 2 - (i % m + d)) + m := by omega
              rw [h1', hper]
            · have hmod' : (i + d) % m = i % m + d - m := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
                have hlt : i % m + d - m < m := by omega
                have hsum : i % m + d = (i % m + d - m) + m := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
                exact (Nat.add_sub_cancel _ _).symm
              rw [hmod']
              have h1' : m + 2 - (i % m + d - m) = 2 * m + 2 - i % m - d := by omega
              rw [h1']
          have hwr_c2 : ∀ i, comp (wr i) (wr (i + 2)) := by
            intro i
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)]
            rw [hwr_add i 2 (by omega)]
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 2) + 2 := by omega
            rw [h1']; exact comp_symm (hcomp2 _)
          have hwr_n2 : ∀ i, wr i ≠ wr (i + 2) := by
            intro i heq
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)] at heq
            rw [hwr_add i 2 (by omega)] at heq
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 2) + 2 := by omega
            rw [h1'] at heq; exact hne2 _ heq.symm
          have hwr_c3 : ∀ i, comp (wr i) (wr (i + 3)) := by
            intro i
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)]
            rw [hwr_add i 3 (by omega)]
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 3) + 3 := by omega
            rw [h1']; exact comp_symm (hcomp3 _)
          have hwr_n3 : ∀ i, wr i ≠ wr (i + 3) := by
            intro i heq
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)] at heq
            rw [hwr_add i 3 (by omega)] at heq
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 3) + 3 := by omega
            rw [h1'] at heq; exact hne3 _ heq.symm
          have hwr02 : ssub (wr 0) (wr 2) := by
            have e0 : wr 0 = w 2 := by
              show w (m + 2 - 0 % m) = w 2
              rw [Nat.zero_mod, Nat.sub_zero, show m + 2 = 2 + m by omega, hper 2]
            have e2 : wr 2 = w 0 := by
              show w (m + 2 - 2 % m) = w 0
              rw [Nat.mod_eq_of_lt (show 2 < m by omega), Nat.add_sub_cancel, show m = 0 + m by omega, hper 0]
            rw [e0, e2]; exact ⟨h, (hne2 0).symm⟩
          exact hcontra wr hwr_per hwr_step hwr_c2 hwr_n2 hwr_c3 hwr_n3 hwr02

theorem no_odd_incWalk_self {n : Nat} {L : List (SetN n)} (ha3 : IsA3Free L)
    {u : SetN n} {k : Nat} (hw : IncWalk L u u k) (hodd : k % 2 = 1) : False := by
  -- Extract a periodic function w : Nat → SetN n from IncWalk L u u k!
  have hget : ∀ (a b : SetN n) (len : Nat), IncWalk L a b len →
      ∃ f : Nat → SetN n, f 0 = a ∧ f len = b ∧
        (∀ i ≤ len, f i ∈ L) ∧ (∀ i < len, inc (f i) (f (i + 1))) := by
    intro a b len h
    induction h with
    | @nil x hx =>
      exact ⟨fun _ => x, rfl, rfl, fun _ _ => hx, fun _ hi => by omega⟩
    | @cons x y z len hx _ hinc _ ih =>
      obtain ⟨f, hf0, hflen, hfmem, hfstep⟩ := ih
      refine ⟨fun i => match i with | 0 => x | j + 1 => f j, rfl, hflen, ?_, ?_⟩
      · intro i hi; cases i with | zero => exact hx | succ j => exact hfmem j (by omega)
      · intro i hi; cases i with
        | zero => simpa [hf0] using hinc
        | succ j => exact hfstep j (by omega)
  obtain ⟨f, hf0, hfk, hfmem, hfstep⟩ := hget u u k hw
  have hk_pos : 0 < k := by omega
  let w : Nat → SetN n := fun i => f (i % k)
  apply no_oddClosedWalk_of_a3Free ha3 k
  refine ⟨hodd, w, fun i => hfmem _ (Nat.le_of_lt (Nat.mod_lt _ hk_pos)),
    fun i => by simp only [w, Nat.add_mod_right], ?_⟩
  intro i
  have hi : i % k < k := Nat.mod_lt _ hk_pos
  by_cases hlast : i % k + 1 = k
  · have hnext : (i + 1) % k = 0 := by
      by_cases hk1 : k = 1
      · subst hk1; simp [Nat.mod_one]
      · have h1' : (i + 1) % k = (i % k + 1) % k := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
        rw [h1', hlast, Nat.mod_self]
    simp only [w, hnext, hf0]
    have hs := hfstep (i % k) hi
    rw [hlast, hfk] at hs
    exact hs
  · have hnext : (i + 1) % k = i % k + 1 := by
      have hlt : i % k + 1 < k := by omega
      have h1' : (i + 1) % k = (i % k + 1) % k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
      rw [h1', Nat.mod_eq_of_lt hlt]
    simp only [w, hnext]; exact hfstep (i % k) hi

private noncomputable local instance (priority := low) (p : Prop) : Decidable p :=
  Classical.propDecidable p

-- Width <= 2 Dilworth theorem: any A3-free list L is covered by two chains C1, C2!
theorem two_chains_of_a3Free {n : Nat} (L : List (SetN n)) (ha3 : IsA3Free L) :
    ∃ (C1 C2 : List (SetN n)),
      IsChain C1 ∧ IsChain C2 ∧
      (∀ x ∈ C1, x ∈ L) ∧ (∀ x ∈ C2, x ∈ L) ∧
      (∀ x ∈ L, x ∈ C1 ∨ x ∈ C2) := by
  suffices h : ∀ k : Nat, ∀ S : List (SetN n), S.length ≤ k → IsA3Free S →
      ∃ (C1 C2 : List (SetN n)),
        IsChain C1 ∧ IsChain C2 ∧
        (∀ x ∈ C1, x ∈ S) ∧ (∀ x ∈ C2, x ∈ S) ∧
        (∀ x ∈ S, x ∈ C1 ∨ x ∈ C2) by
    exact h L.length L (Nat.le_refl _) ha3
  intro k
  induction k with
  | zero =>
    intro S hle _
    cases S with
    | nil => exact ⟨[], [], fun _ h _ _ => (nomatch h), fun _ h _ _ => (nomatch h),
        fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | cons _ _ => simp at hle
  | succ k ih =>
    intro S hle hSa3
    cases S with
    | nil => exact ⟨[], [], fun _ h _ _ => (nomatch h), fun _ h _ _ => (nomatch h),
        fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | cons u rest =>
      letI : DecidablePred (fun v : SetN n => ∃ t, IncWalk (u :: rest) u v t) := inferInstance
      letI : DecidablePred (fun v : SetN n => ∃ t, IncWalk (u :: rest) u v t ∧ t % 2 = 0) := inferInstance
      let compS := (u :: rest).filter (fun v => decide (∃ t, IncWalk (u :: rest) u v t))
      let otherS := (u :: rest).filter (fun v => Bool.not (decide (∃ t, IncWalk (u :: rest) u v t)))
      have hu_comp : u ∈ compS :=
        List.mem_filter.mpr ⟨List.mem_cons_self .., decide_eq_true ⟨0, IncWalk.nil (List.mem_cons_self ..)⟩⟩
      have hother_lt : otherS.length ≤ k := by
        have hlen : otherS.length ≤ rest.length := by
          have : otherS = rest.filter (fun v => Bool.not (decide (∃ t, IncWalk (u :: rest) u v t))) := by
            simp only [otherS, List.filter_cons]
            have h1 : decide (∃ t, IncWalk (u :: rest) u u t) = true :=
              decide_eq_true ⟨0, IncWalk.nil (List.mem_cons_self ..)⟩
            simp [h1]
          rw [this]; exact List.length_filter_le _ _
        simp only [List.length_cons] at hle; omega
      have hother_a3 : IsA3Free otherS := fun a ha b hb c hc =>
        hSa3 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 c (List.mem_filter.mp hc).1
      obtain ⟨D1, D2, hD1c, hD2c, hD1sub, hD2sub, hDcov⟩ := ih otherS hother_lt hother_a3
      let C1 := compS.filter (fun v => decide (∃ t, IncWalk (u :: rest) u v t ∧ t % 2 = 0))
      let C2 := compS.filter (fun v => Bool.not (decide (∃ t, IncWalk (u :: rest) u v t ∧ t % 2 = 0)))
      have hcross : ∀ a ∈ compS, ∀ b ∈ otherS, comp a b := by
        intro a ha b hb
        cases inc_or_comp a b with
        | inl hc => exact hc
        | inr hi =>
          exfalso
          obtain ⟨t, ht⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
          have hbS := (List.mem_filter.mp hb).1
          have hnot : ¬ ∃ t', IncWalk (u :: rest) u b t' := by
            intro hex; have hd := (List.mem_filter.mp hb).2
            rw [decide_eq_true hex] at hd; cases hd
          exact hnot ⟨t + 1, incWalk_append ht (IncWalk.cons (incWalk_mem_right ht) hbS hi (IncWalk.nil hbS))⟩
      have hC1c : IsChain C1 := by
        intro a ha b hb
        cases inc_or_comp a b with
        | inl hc => exact hc
        | inr hi =>
          exfalso
          obtain ⟨t1, h1, hp1⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
          obtain ⟨t2, h2, hp2⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
          have hwalk := incWalk_append h1 (incWalk_append (IncWalk.cons (incWalk_mem_right h1) (incWalk_mem_right h2) hi (IncWalk.nil (incWalk_mem_right h2))) (incWalk_rev h2))
          exact no_odd_incWalk_self hSa3 hwalk (by omega)
      have hC2c : IsChain C2 := by
        intro a ha b hb
        cases inc_or_comp a b with
        | inl hc => exact hc
        | inr hi =>
          exfalso
          obtain ⟨t1, h1⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
          obtain ⟨t2, h2⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hb).1).2
          have hp1 : t1 % 2 = 1 := by
            have hne : t1 % 2 ≠ 0 := fun hz => by
              have hd := (List.mem_filter.mp ha).2
              rw [decide_eq_true ⟨t1, h1, hz⟩] at hd; cases hd
            omega
          have hp2 : t2 % 2 = 1 := by
            have hne : t2 % 2 ≠ 0 := fun hz => by
              have hd := (List.mem_filter.mp hb).2
              rw [decide_eq_true ⟨t2, h2, hz⟩] at hd; cases hd
            omega
          have hwalk := incWalk_append h1 (incWalk_append (IncWalk.cons (incWalk_mem_right h1) (incWalk_mem_right h2) hi (IncWalk.nil (incWalk_mem_right h2))) (incWalk_rev h2))
          exact no_odd_incWalk_self hSa3 hwalk (by omega)
      refine ⟨C1 ++ D1, C2 ++ D2, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
        · exact hC1c a ha1 b hb1
        · exact hcross a (List.mem_filter.mp ha1).1 b (hD1sub b hb2)
        · exact comp_symm (hcross b (List.mem_filter.mp hb1).1 a (hD1sub a ha2))
        · exact hD1c a ha2 b hb2
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
        · exact hC2c a ha1 b hb1
        · exact hcross a (List.mem_filter.mp ha1).1 b (hD2sub b hb2)
        · exact comp_symm (hcross b (List.mem_filter.mp hb1).1 a (hD2sub a ha2))
        · exact hD2c a ha2 b hb2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact (List.mem_filter.mp (List.mem_filter.mp h1).1).1
        · exact (List.mem_filter.mp (hD1sub x h2)).1
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact (List.mem_filter.mp (List.mem_filter.mp h1).1).1
        · exact (List.mem_filter.mp (hD2sub x h2)).1
      · intro x hx
        by_cases hrc : ∃ t, IncWalk (u :: rest) u x t
        · have hxc : x ∈ compS := List.mem_filter.mpr ⟨hx, decide_eq_true hrc⟩
          by_cases hev : ∃ t, IncWalk (u :: rest) u x t ∧ t % 2 = 0
          · exact Or.inl (List.mem_append_left _ (List.mem_filter.mpr ⟨hxc, decide_eq_true hev⟩))
          · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hxc, by rw [decide_eq_false hev]; rfl⟩))
        · have hxo : x ∈ otherS := List.mem_filter.mpr ⟨hx, by rw [decide_eq_false hrc]; rfl⟩
          cases hDcov x hxo with
          | inl h1 => exact Or.inl (List.mem_append_right _ h1)
          | inr h2 => exact Or.inr (List.mem_append_right _ h2)


-- ============================================================================
-- Section 2: Posets V_3 and Lambda_3, duality, and upper bound <= 2n
-- ============================================================================

def isV3 {n : Nat} (a b c d : SetN n) : Prop :=
  ssub a b ∧ ssub a c ∧ ssub a d ∧ inc b c ∧ inc b d ∧ inc c d

def isLambda3 {n : Nat} (a b c d : SetN n) : Prop :=
  ssub b a ∧ ssub c a ∧ ssub d a ∧ inc b c ∧ inc b d ∧ inc c d

theorem isV3_gives_embedding {n : Nat} {a b c d : SetN n} (h : isV3 a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ssub a b ∧ ssub a c ∧ ssub a d ∧ inc b c ∧ inc b d ∧ inc c d :=
  ⟨h.1.2, h.2.1.2, h.2.2.1.2, inc_ne h.2.2.2.1, inc_ne h.2.2.2.2.1, inc_ne h.2.2.2.2.2,
   h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem isLambda3_gives_embedding {n : Nat} {a b c d : SetN n} (h : isLambda3 a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ssub b a ∧ ssub c a ∧ ssub d a ∧ inc b c ∧ inc b d ∧ inc c d :=
  ⟨h.1.2.symm, h.2.1.2.symm, h.2.2.1.2.symm, inc_ne h.2.2.2.1, inc_ne h.2.2.2.2.1, inc_ne h.2.2.2.2.2,
   h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

def V3Free {n : Nat} (F : List (SetN n)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, ¬ isV3 a b c d

def V3Sat {n : Nat} (F : List (SetN n)) : Prop :=
  F.Nodup ∧ V3Free F ∧ ∀ X : SetN n, X ∉ F → ¬ V3Free (X :: F)

def Lambda3Free {n : Nat} (F : List (SetN n)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, ¬ isLambda3 a b c d

def Lambda3Sat {n : Nat} (F : List (SetN n)) : Prop :=
  F.Nodup ∧ Lambda3Free F ∧ ∀ X : SetN n, X ∉ F → ¬ Lambda3Free (X :: F)

theorem isV3_perm_bc {n : Nat} {a b c d : SetN n} (h : isV3 a b c d) : isV3 a c b d :=
  ⟨h.2.1, h.1, h.2.2.1, inc_symm h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

theorem isV3_perm_bd {n : Nat} {a b c d : SetN n} (h : isV3 a b c d) : isV3 a d c b :=
  ⟨h.2.2.1, h.2.1, h.1, inc_symm h.2.2.2.2.2, inc_symm h.2.2.2.2.1, inc_symm h.2.2.2.1⟩

theorem isV3_perm_cd {n : Nat} {a b c d : SetN n} (h : isV3 a b c d) : isV3 a b d c :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, inc_symm h.2.2.2.2.2⟩

theorem v3_of_add {n : Nat} {F : List (SetN n)} {X : SetN n}
    (hfree : V3Free F) (hmax : ∀ Y : SetN n, Y ∉ F → ¬ V3Free (Y :: F)) (hX : X ∉ F) :
    (∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, isV3 X b c d) ∨
    (∃ a ∈ F, ∃ c ∈ F, ∃ d ∈ F, isV3 a X c d) := by
  by_cases h : (∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, isV3 X b c d) ∨
               (∃ a ∈ F, ∃ c ∈ F, ∃ d ∈ F, isV3 a X c d)
  · exact h
  · exfalso
    apply hmax X hX
    intro a ha b hb c hc d hd hv
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hv.1.2 rfl
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hv.2.1.2 rfl
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact hv.2.2.1.2 rfl
          · exact h (Or.inl ⟨b, hb', c, hc', d, hd', hv⟩)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact inc_ne hv.2.2.2.1 rfl
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact inc_ne hv.2.2.2.2.1 rfl
          · exact h (Or.inr ⟨a, ha', c, hc', d, hd', hv⟩)
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact inc_ne hv.2.2.2.2.2 rfl
          · exact h (Or.inr ⟨a, ha', b, hb', d, hd', isV3_perm_bc hv⟩)
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact h (Or.inr ⟨a, ha', c, hc', b, hb', isV3_perm_bd hv⟩)
          · exact hfree a ha' b hb' c hc' d hd' hv

theorem full_mem_of_v3Sat {n : Nat} {F : List (SetN n)} (hsat : V3Sat F) : sFull n ∈ F := by
  by_cases hf : sFull n ∈ F
  · exact hf
  · exfalso
    rcases v3_of_add hsat.2.1 hsat.2.2 hf with ⟨b, _, _, _, _, _, hv⟩ | ⟨_, _, c, _, _, _, hv⟩
    · exact hv.1.2 (sub_antisymm (sub_full b) hv.1.1).symm
    · exact ne_full_of_inc hv.2.2.2.1 rfl

theorem empty_not_mem_gives_a3 {n : Nat} {F : List (SetN n)} (hsat : V3Sat F) (he : sEmpty n ∉ F) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, inc a b ∧ inc a c ∧ inc b c := by
  rcases v3_of_add hsat.2.1 hsat.2.2 he with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, _, _, _, _, _, hv⟩
  · exact ⟨b, hb, c, hc, d, hd, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  · exact False.elim (hv.1.2 (sub_antisymm hv.1.1 (sub_empty a)))

-- Order duality: V_3-saturation and Lambda_3-saturation are equivalent via complement.
theorem v3Sat_of_lambda3Sat {n : Nat} {F : List (SetN n)} (hsat : Lambda3Sat F) :
    V3Sat (F.map sCompl) := by
  refine ⟨nodup_map_inj (fun _ _ h => sCompl_inj h) hsat.1, ?_, ?_⟩
  · intro a ha b hb c hc d hd hv
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact hsat.2.1 a' ha' b' hb' c' hc' d' hd'
      ⟨ssub_sCompl_iff.mp hv.1, ssub_sCompl_iff.mp hv.2.1, ssub_sCompl_iff.mp hv.2.2.1,
       inc_symm (inc_sCompl_iff.mp hv.2.2.2.1),
       inc_symm (inc_sCompl_iff.mp hv.2.2.2.2.1),
       inc_symm (inc_sCompl_iff.mp hv.2.2.2.2.2)⟩
  · intro X hX hfr
    have hXc_not : sCompl X ∉ F := fun hm =>
      hX (List.mem_map.mpr ⟨sCompl X, hm, sCompl_invol X⟩)
    apply hsat.2.2 (sCompl X) hXc_not
    intro a ha b hb c hc d hd hl
    have hmem : ∀ z, z ∈ sCompl X :: F → sCompl z ∈ X :: F.map sCompl := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h'
      · exact List.mem_cons.mpr (Or.inl (sCompl_invol X))
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, h', rfl⟩)
    exact hfr (sCompl a) (hmem a ha) (sCompl b) (hmem b hb) (sCompl c) (hmem c hc) (sCompl d) (hmem d hd)
      ⟨ssub_sCompl_iff.mpr hl.1, ssub_sCompl_iff.mpr hl.2.1, ssub_sCompl_iff.mpr hl.2.2.1,
       inc_symm (inc_sCompl_iff.mpr hl.2.2.2.1),
       inc_symm (inc_sCompl_iff.mpr hl.2.2.2.2.1),
       inc_symm (inc_sCompl_iff.mpr hl.2.2.2.2.2)⟩

-- Upper bound construction: two chains disjoint outside {empty, [n]}, size 2n for all n >= 1.
def prefixSet (n k : Nat) : SetN n := fun j => decide (j.val < k)
def suffixSet (n k : Nat) : SetN n := fun j => decide (n - k ≤ j.val)

def chain1Fam (n : Nat) : List (SetN n) :=
  (List.range (n + 1)).map (prefixSet n)

def chain2Fam (n : Nat) : List (SetN n) :=
  (List.range (n - 1)).map (fun t => suffixSet n (t + 1))

def twoChainsFam (n : Nat) : List (SetN n) :=
  chain1Fam n ++ chain2Fam n

theorem twoChainsFam_v3_sat {n : Nat} (hn : 1 ≤ n) :
    V3Sat (twoChainsFam n) ∧ (twoChainsFam n).length = 2 * n := by
  have hlen : (twoChainsFam n).length = 2 * n := by
    simp only [twoChainsFam, chain1Fam, chain2Fam, List.length_append, List.length_map, List.length_range]
    omega
  have hc1_nd : (chain1Fam n).Nodup := by
    have hinj : ∀ x ∈ List.range (n + 1), ∀ y ∈ List.range (n + 1), prefixSet n x = prefixSet n y → x = y := by
      intro x hx y hy heq
      have hx' := List.mem_range.mp hx
      have hy' := List.mem_range.mp hy
      by_cases hne : x = y
      · exact hne
      · exfalso
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hval := congrFun heq ⟨x, by omega⟩
          simp [prefixSet, hlt] at hval
        · have hval := congrFun heq ⟨y, by omega⟩
          simp [prefixSet, hgt] at hval
    suffices h : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, prefixSet n x = prefixSet n y → x = y) → (l.map (prefixSet n)).Nodup from
      h _ List.nodup_range hinj
    intro l hl hi; induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hl
      refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx y hy => hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
      exact han (hi x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq ▸ hx)
  have hc2_nd : (chain2Fam n).Nodup := by
    have hinj : ∀ x ∈ List.range (n - 1), ∀ y ∈ List.range (n - 1),
        suffixSet n (x + 1) = suffixSet n (y + 1) → x = y := by
      intro x hx y hy heq
      have hx' := List.mem_range.mp hx
      have hy' := List.mem_range.mp hy
      by_cases hne : x = y
      · exact hne
      · exfalso
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hval := congrFun heq ⟨n - (y + 1), by omega⟩
          have h1 : ¬ (n - (x + 1) ≤ n - (y + 1)) := by omega
          simp [suffixSet, h1] at hval
        · have hval := congrFun heq ⟨n - (x + 1), by omega⟩
          have h1 : ¬ (n - (y + 1) ≤ n - (x + 1)) := by omega
          simp [suffixSet, h1] at hval
    suffices h : ∀ l : List Nat, l.Nodup →
        (∀ x ∈ l, ∀ y ∈ l, suffixSet n (x + 1) = suffixSet n (y + 1) → x = y) →
        (l.map (fun t => suffixSet n (t + 1))).Nodup from
      h _ List.nodup_range hinj
    intro l hl hi; induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hl
      refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx y hy => hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
      exact han (hi x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq ▸ hx)
  have hdisj : ∀ A ∈ chain1Fam n, A ∉ chain2Fam n := by
    intro A h1 h2
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp h2
    have hk' := List.mem_range.mp hk
    have ht' := List.mem_range.mp ht
    have h0 := congrFun heq ⟨0, by omega⟩
    have hn1 := congrFun heq ⟨n - 1, by omega⟩
    have hf0 : ¬ (n - (t + 1) ≤ 0) := by omega
    have htn1 : n - (t + 1) ≤ n - 1 := by omega
    simp [prefixSet, suffixSet, hf0, htn1] at h0 hn1
    omega
  have hnd : (twoChainsFam n).Nodup := nodup_append_disj hc1_nd hc2_nd hdisj
  have hc1_chain : IsChain (chain1Fam n) := by
    intro a ha b hb
    obtain ⟨k1, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k2, _, rfl⟩ := List.mem_map.mp hb
    rcases Nat.le_total k1 k2 with h | h
    · left; intro j hj; simp only [prefixSet, decide_eq_true_eq] at hj ⊢; omega
    · right; intro j hj; simp only [prefixSet, decide_eq_true_eq] at hj ⊢; omega
  have hc2_chain : IsChain (chain2Fam n) := by
    intro a ha b hb
    obtain ⟨t1, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨t2, _, rfl⟩ := List.mem_map.mp hb
    rcases Nat.le_total t1 t2 with h | h
    · left; intro j hj; simp only [suffixSet, decide_eq_true_eq] at hj ⊢; omega
    · right; intro j hj; simp only [suffixSet, decide_eq_true_eq] at hj ⊢; omega
  have hfree : V3Free (twoChainsFam n) := by
    intro _ _ b hb c hc d hd hv
    have hnc : ∀ (L : List (SetN n)), IsChain L → ∀ x ∈ L, ∀ y ∈ L, inc x y → False :=
      fun L hL x hx y hy hxy => match hL x hx y hy with | Or.inl h => hxy.1 h | Or.inr h => hxy.2 h
    rcases List.mem_append.mp hb with hb1 | hb2 <;>
    rcases List.mem_append.mp hc with hc1 | hc2 <;>
    rcases List.mem_append.mp hd with hd1 | hd2
    · exact hnc _ hc1_chain b hb1 c hc1 hv.2.2.2.1
    · exact hnc _ hc1_chain b hb1 c hc1 hv.2.2.2.1
    · exact hnc _ hc1_chain b hb1 d hd1 hv.2.2.2.2.1
    · exact hnc _ hc2_chain c hc2 d hd2 hv.2.2.2.2.2
    · exact hnc _ hc1_chain c hc1 d hd1 hv.2.2.2.2.2
    · exact hnc _ hc2_chain b hb2 d hd2 hv.2.2.2.2.1
    · exact hnc _ hc2_chain b hb2 c hc2 hv.2.2.2.1
    · exact hnc _ hc2_chain b hb2 c hc2 hv.2.2.2.1
  have hmax : ∀ X : SetN n, X ∉ twoChainsFam n → ¬ V3Free (X :: twoChainsFam n) := by
    intro X hX hfr
    have hemp_mem : sEmpty n ∈ twoChainsFam n :=
      List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), sExt (fun _ => by simp [prefixSet, sEmpty])⟩)
    have hfull_mem : sFull n ∈ twoChainsFam n :=
      List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), sExt (fun j => by simp [prefixSet, sFull, j.isLt])⟩)
    have hX_ne_e : X ≠ sEmpty n := fun e => hX (e ▸ hemp_mem)
    have hX_ne_f : X ≠ sFull n := fun e => hX (e ▸ hfull_mem)
    -- Find min index i0 with X i0 = false, and max index q0 with X q0 = false.
    have hex_f : ∃ j : Fin n, X j = false := by
      by_cases hh : ∃ j : Fin n, X j = false
      · exact hh
      · exfalso; apply hX_ne_f; apply sExt; intro j
        cases hj : X j
        · exact False.elim (hh ⟨j, hj⟩)
        · rfl
    have hex_t : ∃ j : Fin n, X j = true := by
      by_cases hh : ∃ j : Fin n, X j = true
      · exact hh
      · exfalso; apply hX_ne_e; apply sExt; intro j
        cases hj : X j
        · rfl
        · exact False.elim (hh ⟨j, hj⟩)
    let fList := (List.finRange n).filter (fun j => Bool.not (X j))
    let tList := (List.finRange n).filter (fun j => X j)
    have hf_ne : fList ≠ [] := by
      obtain ⟨j, hj⟩ := hex_f
      have hm : j ∈ fList := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj]⟩
      intro e; rw [e] at hm; cases hm
    have ht_ne : tList ≠ [] := by
      obtain ⟨j, hj⟩ := hex_t
      have hm : j ∈ tList := List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
      intro e; rw [e] at hm; cases hm
    have hmin_ex : ∀ l : List (Fin n), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, m.val ≤ x.val := by
      intro l; induction l with
      | nil => intro h; exact False.elim (h rfl)
      | cons a as ih =>
        intro _
        cases as with
        | nil => exact ⟨a, List.mem_cons_self .., fun x hx => by
            cases List.mem_cons.mp hx with | inl e => subst e; exact Nat.le_refl _ | inr h => cases h⟩
        | cons b bs =>
          obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil b bs)
          by_cases h : a.val ≤ m.val
          · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
            cases List.mem_cons.mp hx with
            | inl e => subst e; exact Nat.le_refl _
            | inr h' => exact Nat.le_trans h (hle x h')
          · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
            cases List.mem_cons.mp hx with
            | inl e => subst e; omega
            | inr h' => exact hle x h'
    have hmax_ex : ∀ l : List (Fin n), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, x.val ≤ m.val := by
      intro l; induction l with
      | nil => intro h; exact False.elim (h rfl)
      | cons a as ih =>
        intro _
        cases as with
        | nil => exact ⟨a, List.mem_cons_self .., fun x hx => by
            cases List.mem_cons.mp hx with | inl e => subst e; exact Nat.le_refl _ | inr h => cases h⟩
        | cons b bs =>
          obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil b bs)
          by_cases h : m.val ≤ a.val
          · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
            cases List.mem_cons.mp hx with
            | inl e => subst e; exact Nat.le_refl _
            | inr h' => exact Nat.le_trans (hle x h') h
          · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
            cases List.mem_cons.mp hx with
            | inl e => subst e; omega
            | inr h' => exact hle x h'
    obtain ⟨i0, hi0_m, hi0_min⟩ := hmin_ex fList hf_ne
    obtain ⟨j0, hj0_m, hj0_max⟩ := hmax_ex tList ht_ne
    obtain ⟨p0, hp0_m, hp0_min⟩ := hmin_ex tList ht_ne
    obtain ⟨q0, hq0_m, hq0_max⟩ := hmax_ex fList hf_ne
    have hi0_f : X i0 = false := by
      have := (List.mem_filter.mp hi0_m).2; cases h : X i0 <;> simp_all
    have hq0_f : X q0 = false := by
      have := (List.mem_filter.mp hq0_m).2; cases h : X q0 <;> simp_all
    have hj0_t : X j0 = true := (List.mem_filter.mp hj0_m).2
    have hp0_t : X p0 = true := (List.mem_filter.mp hp0_m).2
    have hi0_lt_j0 : i0.val < j0.val := by
      by_cases hlt' : i0.val < j0.val
      · exact hlt'
      · exfalso
        apply hX; apply List.mem_append_left
        refine List.mem_map.mpr ⟨i0.val, List.mem_range.mpr (by omega), sExt (fun j => ?_)⟩
        simp only [prefixSet]
        by_cases hlt : j.val < i0.val
        · simp only [decide_eq_true hlt]
          cases hXj : X j
          · exfalso; have := hi0_min j (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hXj]⟩); omega
          · rfl
        · simp only [decide_eq_false hlt]
          cases hXj : X j
          · rfl
          · exfalso
            have hi0_ne_j0 : i0.val ≠ j0.val := fun e => by
              have : i0 = j0 := Fin.ext e; rw [this, hj0_t] at hi0_f; cases hi0_f
            have := hj0_max j (List.mem_filter.mpr ⟨List.mem_finRange j, hXj⟩); omega
    have hp0_lt_q0 : p0.val < q0.val := by
      by_cases hlt' : p0.val < q0.val
      · exact hlt'
      · exfalso
        apply hX; apply List.mem_append_right
        have hq_lt_n1 : q0.val < n - 1 := by
          have hpos : 0 < n - (q0.val + 1) ∨ n - (q0.val + 1) = 0 := by omega
          cases hpos with
          | inl _ => omega
          | inr hz =>
            have hq_eq : q0.val = n - 1 := by omega
            by_cases hpn : p0.val = n - 1
            · have : p0 = q0 := Fin.ext (by omega)
              rw [this, hq0_f] at hp0_t; cases hp0_t
            · omega
        refine List.mem_map.mpr ⟨n - q0.val - 2, List.mem_range.mpr (by omega), sExt (fun j => ?_)⟩
        simp only [suffixSet]
        have hsub : n - (n - q0.val - 2 + 1) = q0.val + 1 := by omega
        rw [hsub]
        by_cases hle' : q0.val + 1 ≤ j.val
        · simp only [decide_eq_true hle']
          cases hXj : X j
          · exfalso; have := hq0_max j (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hXj]⟩); omega
          · rfl
        · simp only [decide_eq_false hle']
          cases hXj : X j
          · rfl
          · exfalso
            have hp0_ne_q0 : p0.val ≠ q0.val := fun e => by
              have : p0 = q0 := Fin.ext e; rw [this, hq0_f] at hp0_t; cases hp0_t
            have := hp0_min j (List.mem_filter.mpr ⟨List.mem_finRange j, hXj⟩); omega
    let u1 := prefixSet n (i0.val + 1)
    let u2 := suffixSet n (n - q0.val)
    have hu1_mem : u1 ∈ twoChainsFam n :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i0.val + 1, List.mem_range.mpr (by omega), rfl⟩)
    have hu2_mem : u2 ∈ twoChainsFam n :=
      List.mem_append_right _ (List.mem_map.mpr ⟨n - q0.val - 1, List.mem_range.mpr (by omega), by
        show suffixSet n (n - q0.val - 1 + 1) = suffixSet n (n - q0.val)
        congr 1; omega⟩)
    have hX_u1 : inc X u1 := by
      constructor
      · intro h; have := h j0 hj0_t; simp only [u1, prefixSet, decide_eq_true_eq] at this; omega
      · intro h; have := h i0 (by simp only [u1, prefixSet, decide_eq_true_eq]; omega); rw [hi0_f] at this; cases this
    have hX_u2 : inc X u2 := by
      constructor
      · intro h; have := h p0 hp0_t; simp only [u2, suffixSet, decide_eq_true_eq] at this; omega
      · intro h; have := h q0 (by simp only [u2, suffixSet, decide_eq_true_eq]; omega); rw [hq0_f] at this; cases this
    have hu1_u2 : inc u1 u2 := by
      constructor
      · intro h; have := h ⟨0, by omega⟩ (by simp only [u1, prefixSet, decide_eq_true_eq]; omega)
        simp only [u2, suffixSet, decide_eq_true_eq] at this; omega
      · intro h; have := h ⟨n - 1, by omega⟩ (by simp only [u2, suffixSet, decide_eq_true_eq]; omega)
        simp only [u1, prefixSet, decide_eq_true_eq] at this; omega
    exact hfr (sEmpty n) (List.mem_cons_of_mem _ hemp_mem)
      X (List.mem_cons_self ..)
      u1 (List.mem_cons_of_mem _ hu1_mem)
      u2 (List.mem_cons_of_mem _ hu2_mem)
      ⟨⟨sub_empty X, hX_ne_e.symm⟩,
       ⟨sub_empty u1, (ne_empty_of_inc (inc_symm hX_u1)).symm⟩,
       ⟨sub_empty u2, (ne_empty_of_inc (inc_symm hX_u2)).symm⟩,
       hX_u1, hX_u2, hu1_u2⟩
  exact ⟨⟨hnd, hfree, hmax⟩, hlen⟩

-- ============================================================================
-- Section 3: Exact 2n bound when empty belongs to F (empty_mem_v3Sat_ge_2n)
-- ============================================================================

-- Helper: for any chain C1 covering part of F (with empty ∈ F, F \ {empty} A3-free),
-- if F \ C1 is also a chain, then |F ∩ C1| >= n + 1!
theorem full_chain_of_two_chain_cover_v3 {n : Nat} {F C1 C2 : List (SetN n)}
    (hsat : V3Sat F) (hempty : sEmpty n ∈ F) (hfull : sFull n ∈ F)
    (hC1c : IsChain C1) (hC2c : IsChain C2)
    (hC1sub : ∀ x ∈ C1, x ∈ F) (hC2sub : ∀ x ∈ C2, x ∈ F)
    (hcov : ∀ x ∈ F, x ≠ sEmpty n → x ∈ C1 ∨ x ∈ C2)
    (he_C1 : sEmpty n ∈ C1) (hf_C1 : sFull n ∈ C1) :
    n + 1 ≤ (F.filter (fun X => decide (X ∈ C1))).length := by
  have _ := hfull
  have _ := hC2sub
  have ⟨hnd, hfree, hmax⟩ := hsat
  have hF_no_a3 : IsA3Free (F.erase (sEmpty n)) := by
    intro a ha b hb c hc ⟨hab, hbc, hac⟩
    have haF := List.mem_of_mem_erase ha
    have hbF := List.mem_of_mem_erase hb
    have hcF := List.mem_of_mem_erase hc
    exact hfree (sEmpty n) hempty a haF b hbF c hcF
      ⟨⟨sub_empty a, (ne_empty_of_inc hab).symm⟩,
       ⟨sub_empty b, (ne_empty_of_inc hbc).symm⟩,
       ⟨sub_empty c, (ne_empty_of_inc (inc_symm hac)).symm⟩,
       hab, hac, hbc⟩
  have hstep_len : ∀ k : Nat, ∀ A ∈ C1, sCard A = k →
      k + 1 ≤ (F.filter (fun X => decide (X ∈ C1 ∧ sCard X ≤ k))).length := by
    intro k; induction k with
    | zero =>
      intro A hA hcard
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hC1sub A hA, decide_eq_true ⟨hA, by omega⟩⟩)
    | succ k ih =>
      intro A hA hcard
      have hne : A ≠ sEmpty n := fun e => by rw [e, sCard_empty] at hcard; omega
      obtain ⟨B, hB, _, hBA, hcovB⟩ := exists_covered_by (L := C1) he_C1 ⟨sub_empty A, hne.symm⟩
      obtain ⟨r, hBr, hAr⟩ := ssub_exists hBA
      have hno_gap : ∀ X : SetN n, X ∉ F → (∀ Y ∈ C1, comp X Y) → False := by
        intro X hX hcomp
        have hin_C2 : ∀ Y ∈ F, inc X Y → Y ∈ C2 := by
          intro Y hYF hXY
          cases hcov Y hYF (ne_empty_of_inc (inc_symm hXY)) with
          | inl h1 =>
            exfalso
            cases hcomp Y h1 with
            | inl h => exact hXY.1 h
            | inr h => exact hXY.2 h
          | inr h2 => exact h2
        rcases v3_of_add hfree hmax hX with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, ha, c, hc, d, hd, hv⟩
        · exact hF_no_a3 b (List.mem_erase_of_ne (ne_empty_of_inc hv.2.2.2.1) |>.mpr hb)
            c (List.mem_erase_of_ne (ne_empty_of_inc hv.2.2.2.2.2) |>.mpr hc)
            d (List.mem_erase_of_ne (ne_empty_of_inc (inc_symm hv.2.2.2.2.1)) |>.mpr hd)
            ⟨hv.2.2.2.1, hv.2.2.2.2.2, hv.2.2.2.2.1⟩
        · have h1 := hin_C2 c hc hv.2.2.2.1
          have h2 := hin_C2 d hd hv.2.2.2.2.1
          cases hC2c c h1 d h2 with
          | inl h => exact hv.2.2.2.2.2.1 h
          | inr h => exact hv.2.2.2.2.2.2 h
      have heq : A = sInsert B r := by
        cases gap_eq_single_or_two hBA.1 hBr hAr with
        | inl e => exact e
        | inr h2 =>
          obtain ⟨r2, hBr2, hAr2, hr2ne⟩ := h2
          have hX1_not : sInsert B r ∉ C1 := by
            intro hm
            have s1 := ssub_insert hBr
            have s2 := ssub_insert_of_ssub_ne hBA.1 hBr hAr ⟨r2, hBr2, hAr2, hr2ne⟩
            cases hcovB _ hm s1.1 s2.1 with | inl e => exact s1.2 e.symm | inr e => exact s2.2 e
          have hX2_not : sInsert B r2 ∉ C1 := by
            intro hm
            have s1 := ssub_insert hBr2
            have s2 := ssub_insert_of_ssub_ne hBA.1 hBr2 hAr2 ⟨r, hBr, hAr, hr2ne.symm⟩
            cases hcovB _ hm s1.1 s2.1 with | inl e => exact s1.2 e.symm | inr e => exact s2.2 e
          have hcomp_ins : ∀ i : Fin n, B i = false → A i = true → ∀ Y ∈ C1, comp (sInsert B i) Y := by
            intro i hBi hAi Y hY
            cases hC1c B hB Y hY with
            | inl hBY =>
              cases eq_or_ssub_of_sub hBY with
              | inl e => exact Or.inr (e ▸ (ssub_insert hBi).1)
              | inr s1 =>
                cases hC1c A hA Y hY with
                | inl hAY => exact Or.inl (sub_trans (sub_insert_of_sub hBA.1 hAi) hAY)
                | inr hYA =>
                  cases hcovB Y hY s1.1 hYA with
                  | inl e => exact False.elim (s1.2 e.symm)
                  | inr e => exact Or.inl (e ▸ sub_insert_of_sub hBA.1 hAi)
            | inr hYB => exact Or.inr (sub_trans hYB (ssub_insert hBi).1)
          have hX1_F : sInsert B r ∈ F := by
            by_cases h : sInsert B r ∈ F; exact h
            exact False.elim (hno_gap _ h (hcomp_ins r hBr hAr))
          have hX2_F : sInsert B r2 ∈ F := by
            by_cases h : sInsert B r2 ∈ F; exact h
            exact False.elim (hno_gap _ h (hcomp_ins r2 hBr2 hAr2))
          have hX1_C2 : sInsert B r ∈ C2 :=
            (hcov _ hX1_F (ne_empty_of_true (i := r) (by simp [sInsert]))).resolve_left hX1_not
          have hX2_C2 : sInsert B r2 ∈ C2 :=
            (hcov _ hX2_F (ne_empty_of_true (i := r2) (by simp [sInsert]))).resolve_left hX2_not
          exfalso
          cases hC2c _ hX1_C2 _ hX2_C2 with
          | inl hs =>
            have := hs r (by simp [sInsert])
            simp [sInsert, hr2ne.symm] at this; rw [hBr] at this; cases this
          | inr hs =>
            have := hs r2 (by simp [sInsert])
            simp [sInsert, hr2ne] at this; rw [hBr2] at this; cases this
      have hBc : sCard B = k := by
        have := sCard_insert hBr; rw [← heq, hcard] at this; omega
      have hih := ih B hB hBc
      have hA_in : A ∈ F.filter (fun X => decide (X ∈ C1 ∧ sCard X ≤ k + 1)) :=
        List.mem_filter.mpr ⟨hC1sub A hA, decide_eq_true ⟨hA, by omega⟩⟩
      have hsub_er : ∀ X ∈ F.filter (fun X => decide (X ∈ C1 ∧ sCard X ≤ k)),
          X ∈ (F.filter (fun X => decide (X ∈ C1 ∧ sCard X ≤ k + 1))).erase A := by
        intro X hX
        have ⟨hXF, hXd⟩ := List.mem_filter.mp hX
        have ⟨hXc, hXle⟩ := of_decide_eq_true hXd
        exact List.mem_erase_of_ne (fun e => by rw [e, hcard] at hXle; omega) |>.mpr
          (List.mem_filter.mpr ⟨hXF, decide_eq_true ⟨hXc, by omega⟩⟩)
      have hle_er := length_le_of_subset_nodup (nodup_filter_ok _ hnd) hsub_er
      have hpe := length_erase_pos hA_in
      omega
  have h1 := hstep_len n (sFull n) hf_C1 (sCard_full n)
  have h2 : (F.filter (fun X => decide (X ∈ C1 ∧ sCard X ≤ n))).length ≤
      (F.filter (fun X => decide (X ∈ C1))).length :=
    length_le_of_subset_nodup (nodup_filter_ok _ hnd) (fun X hX => by
      have ⟨hXF, hXd⟩ := List.mem_filter.mp hX
      exact List.mem_filter.mpr ⟨hXF, decide_eq_true (of_decide_eq_true hXd).1⟩)
  omega

theorem empty_mem_v3Sat_ge_2n {n : Nat} {F : List (SetN n)} (hn : 1 ≤ n)
    (hsat : V3Sat F) (hempty : sEmpty n ∈ F) : 2 * n ≤ F.length := by
  have _ := hn
  have hfull := full_mem_of_v3Sat hsat
  have hF_no_a3 : IsA3Free (F.erase (sEmpty n)) := by
    intro a ha b hb c hc ⟨hab, hbc, hac⟩
    have haF := List.mem_of_mem_erase ha
    have hbF := List.mem_of_mem_erase hb
    have hcF := List.mem_of_mem_erase hc
    exact hsat.2.1 (sEmpty n) hempty a haF b hbF c hcF
      ⟨⟨sub_empty a, (ne_empty_of_inc hab).symm⟩,
       ⟨sub_empty b, (ne_empty_of_inc hbc).symm⟩,
       ⟨sub_empty c, (ne_empty_of_inc (inc_symm hac)).symm⟩,
       hab, hac, hbc⟩
  obtain ⟨C1, C2, hC1c, hC2c, hC1sub, hC2sub, hcov⟩ := two_chains_of_a3Free (F.erase (sEmpty n)) hF_no_a3
  let ch1 : List (SetN n) := sEmpty n :: sFull n :: C1
  have hch1_chain : IsChain ch1 := fun a ha b hb => by
    rcases List.mem_cons.mp ha with rfl | ha1
    · exact Or.inl (sub_empty b)
    · rcases List.mem_cons.mp ha1 with rfl | ha2
      · exact Or.inr (sub_full b)
      · rcases List.mem_cons.mp hb with rfl | hb1
        · exact Or.inr (sub_empty a)
        · rcases List.mem_cons.mp hb1 with rfl | hb2
          · exact Or.inl (sub_full a)
          · exact hC1c a ha2 b hb2
  have hch1_sub : ∀ x ∈ ch1, x ∈ F := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact hempty
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact hfull
      · exact List.mem_of_mem_erase (hC1sub x hx2)
  have hch1_len : n + 1 ≤ (F.filter (fun X => decide (X ∈ ch1))).length :=
    full_chain_of_two_chain_cover_v3 hsat hempty hfull hch1_chain hC2c hch1_sub
      (fun x hx => List.mem_of_mem_erase (hC2sub x hx))
      (fun x hx hne => match hcov x (List.mem_erase_of_ne hne |>.mpr hx) with
        | Or.inl h1 => Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
        | Or.inr h2 => Or.inr h2)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  -- Now take ch2 = empty :: full :: (F.filter (∉ ch1)) ⊆ {empty, full} ∪ C2!
  let rest2 := F.filter (fun X => decide (X ≠ sEmpty n ∧ X ∉ ch1))
  have hrest2_sub_C2 : ∀ x ∈ rest2, x ∈ C2 := fun x hx => by
    have ⟨hXF, hXd⟩ := List.mem_filter.mp hx
    have ⟨hne, hnc1⟩ := of_decide_eq_true hXd
    cases hcov x (List.mem_erase_of_ne hne |>.mpr hXF) with
    | inl h1 => exact False.elim (hnc1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)))
    | inr h2 => exact h2
  let ch2 : List (SetN n) := sEmpty n :: sFull n :: rest2
  have hch2_chain : IsChain ch2 := fun a ha b hb => by
    rcases List.mem_cons.mp ha with rfl | ha1
    · exact Or.inl (sub_empty b)
    · rcases List.mem_cons.mp ha1 with rfl | ha2
      · exact Or.inr (sub_full b)
      · rcases List.mem_cons.mp hb with rfl | hb1
        · exact Or.inr (sub_empty a)
        · rcases List.mem_cons.mp hb1 with rfl | hb2
          · exact Or.inl (sub_full a)
          · exact hC2c a (hrest2_sub_C2 a ha2) b (hrest2_sub_C2 b hb2)
  have hch2_sub : ∀ x ∈ ch2, x ∈ F := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact hempty
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact hfull
      · exact (List.mem_filter.mp hx2).1
  have hch2_len : n + 1 ≤ (F.filter (fun X => decide (X ∈ ch2))).length :=
    full_chain_of_two_chain_cover_v3 hsat hempty hfull hch2_chain hch1_chain hch2_sub hch1_sub
      (fun x hx hne => by
        by_cases h1 : x ∈ ch1
        · exact Or.inr h1
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨hne, h1⟩⟩))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  -- Partition F into (F ∩ ch1) and rest2!
  have hpart : (F.filter (fun X => decide (X ∈ ch1))).length + rest2.length = F.length := by
    have hsum : ∀ xs : List (SetN n),
        xs.countP (fun X => decide (X ∈ ch1)) +
        xs.countP (fun X => decide (X ≠ sEmpty n ∧ X ∉ ch1)) = xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.countP_cons, List.length_cons]
        by_cases h1 : a ∈ ch1
        · have h1' : decide (a ∈ ch1) = true := decide_eq_true h1
          have h2' : decide (a ≠ sEmpty n ∧ a ∉ ch1) = false := decide_eq_false (fun ⟨_, h⟩ => h h1)
          rw [h1', h2']; simp only [Bool.false_eq_true, ite_true, ite_false]; omega
        · have hne : a ≠ sEmpty n := fun e => h1 (e ▸ List.mem_cons_self ..)
          have h1' : decide (a ∈ ch1) = false := decide_eq_false h1
          have h2' : decide (a ≠ sEmpty n ∧ a ∉ ch1) = true := decide_eq_true ⟨hne, h1⟩
          rw [h1', h2']; simp only [Bool.false_eq_true, ite_true, ite_false]; omega
    have h1 := hsum F
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h1
    exact h1
  -- Also |F ∩ ch2| <= rest2.length + 2 (since ch2 = empty :: full :: rest2).
  have hch2_upper : (F.filter (fun X => decide (X ∈ ch2))).length ≤ rest2.length + 2 := by
    have hle := length_le_of_subset_nodup (nodup_filter_ok _ hsat.1) (l2 := ch2)
      (fun X hX => of_decide_eq_true (List.mem_filter.mp hX).2)
    simpa [ch2, List.length_cons] using hle
  omega

-- ============================================================================
-- Section 4: Brownlie-Jaffe Theta structure, Lemma 2, Proposition 3, Lemma 3
-- ============================================================================

def IsTheta {n : Nat} (X Y A B C : SetN n) : Prop :=
  ssub A Y ∧ ssub Y X ∧ ssub A B ∧ ssub B X ∧ ssub Y C ∧
  inc B Y ∧ inc B C ∧ inc X C

-- Clean Lemma 2 assuming gap size >= 2!
theorem lemma2_v3_gap2 {n : Nat} {F : List (SetN n)} (hsat : V3Sat F)
    {X Y : SetN n} (hX : X ∈ F) (hY : Y ∈ F) (hYX : ssub Y X)
    (hcov : ∀ D ∈ F, sub Y D → sub D X → D = Y ∨ D = X)
    {i : Fin n} (hYi : Y i = false) (hXi : X i = true)
    (h2 : ∃ j : Fin n, Y j = false ∧ X j = true ∧ j ≠ i) :
    (∃ Z ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
      Z i = true ∧ sub Z (sInsert Y i) ∧
      ssub Z Q ∧ ssub Z R ∧ inc Q R ∧ inc Q (sInsert Y i) ∧ inc R (sInsert Y i)) ∨
    (∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, IsTheta X Y A B C) := by
  have ⟨_, hfree, hmax⟩ := hsat
  have hW_not : sInsert Y i ∉ F := by
    intro hm
    have s1 := ssub_insert hYi
    have s2 := ssub_insert_of_ssub_ne hYX.1 hYi hXi h2
    cases hcov _ hm s1.1 s2.1 with
    | inl e => exact s1.2 e.symm
    | inr e => exact s2.2 e
  have sYW := ssub_insert hYi
  have sWX := ssub_insert_of_ssub_ne hYX.1 hYi hXi h2
  rcases v3_of_add hfree hmax hW_not with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, ha, b, hb, c, hc, hv⟩
  · -- W cannot be bottom of V_3 (else {Y, b, c, d} is a V_3 in F).
    exact False.elim (hfree Y hY b hb c hc d hd
      ⟨ssub_trans sYW hv.1, ssub_trans sYW hv.2.1, ssub_trans sYW hv.2.2.1, hv.2.2.2⟩)
  · -- W is top of V_3: a ⊂ W, a ⊂ b, a ⊂ c, {W, b, c} pairwise incomparable.
    by_cases haY : sub a Y
    · right
      have htheta_branch : ∀ (u v : SetN n), u ∈ F → v ∈ F →
          ssub a u → ssub a v → inc u v → inc (sInsert Y i) u → inc (sInsert Y i) v →
          sub u X →
          ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, IsTheta X Y A B C := by
        intro u v hu hv hau hav huv hWu hWv huX
        have hu_ss_X : ssub u X := ⟨huX, fun e => hWu.1 (e ▸ sWX.1)⟩
        have hu_inc_Y : inc u Y := by
          constructor
          · intro huY; exact hWu.2 (sub_trans huY sYW.1)
          · intro hYu
            cases hcov u hu hYu huX with
            | inl e => exact hWu.2 (e ▸ sYW.1)
            | inr e => exact hu_ss_X.2 e
        have ha_ss_Y : ssub a Y := by
          cases eq_or_ssub_of_sub haY with
          | inl e => exact False.elim (hu_inc_Y.2 (e ▸ hau.1))
          | inr hs => exact hs
        have hY_ss_v : ssub Y v := by
          cases inc_or_comp Y v with
          | inl hc =>
            cases hc with
            | inl hYv => exact ⟨hYv, fun e => hWv.2 (e ▸ sYW.1)⟩
            | inr hvY => exact False.elim (hWv.2 (sub_trans hvY sYW.1))
          | inr hi =>
            exact False.elim (hfree a ha Y hY u hu v hv ⟨ha_ss_Y, hau, hav, inc_symm hu_inc_Y, hi, huv⟩)
        have hX_inc_v : inc X v := by
          constructor
          · intro hXv; exact hWv.1 (sub_trans sWX.1 hXv)
          · intro hvX
            cases hcov v hv hY_ss_v.1 hvX with
            | inl e => exact hY_ss_v.2 e.symm
            | inr e => exact hWv.1 (e ▸ sWX.1)
        exact ⟨a, ha, u, hu, v, hv, ha_ss_Y, hYX, hau, hu_ss_X, hY_ss_v, hu_inc_Y, huv, hX_inc_v⟩
      cases inc_or_comp b X with
      | inl hc =>
        cases hc with
        | inl hbX => exact htheta_branch b c hb hc hv.2.1 hv.2.2.1 hv.2.2.2.2.2 hv.2.2.2.1 hv.2.2.2.2.1 hbX
        | inr hXb => exact False.elim (hv.2.2.2.1.1 (sub_trans sWX.1 hXb))
      | inr hXb =>
        cases inc_or_comp c X with
        | inl hc =>
          cases hc with
          | inl hcX => exact htheta_branch c b hc hb hv.2.2.1 hv.2.1 (inc_symm hv.2.2.2.2.2) hv.2.2.2.2.1 hv.2.2.2.1 hcX
          | inr hXc => exact False.elim (hv.2.2.2.2.1.1 (sub_trans sWX.1 hXc))
        | inr hXc =>
          exfalso
          have haX : ssub a X := ssub_of_sub_of_ssub haY hYX
          exact hfree a ha X hX b hb c hc ⟨haX, hv.2.1, hv.2.2.1, inc_symm hXb, inc_symm hXc, hv.2.2.2.2.2⟩
    · -- a ⊄ Y and a ⊂ Y ∪ {i} => a i = true!
      left
      obtain ⟨k, hak, hYk⟩ := not_sub_exists haY
      have hki : k = i := by
        have h := hv.1.1 k hak
        by_cases he : k = i
        · exact he
        · simp [sInsert, he] at h; rw [hYk] at h; cases h
      exact ⟨a, ha, b, hb, c, hc, hki ▸ hak, hv.1.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.2,
        inc_symm hv.2.2.2.1, inc_symm hv.2.2.2.2.1⟩

-- Proposition 3 (arXiv:2507.08353v2): replace B by Y2 covered by X.
theorem prop3_v3 {n : Nat} {F : List (SetN n)}
    {X Y A B C : SetN n} (hB : B ∈ F)
    (hcov : ∀ D ∈ F, sub Y D → sub D X → D = Y ∨ D = X)
    (htheta : IsTheta X Y A B C) :
    ∃ Y2 ∈ F, ssub Y2 X ∧ (∀ D ∈ F, sub Y2 D → sub D X → D = Y2 ∨ D = X) ∧ IsTheta X Y A Y2 C := by
  obtain ⟨Y2, hY2, hBY2, hY2X, hcov2⟩ := exists_covered_by hB htheta.2.2.2.1
  refine ⟨Y2, hY2, hY2X, hcov2, htheta.1, htheta.2.1, ssub_of_ssub_of_sub htheta.2.2.1 hBY2, hY2X, htheta.2.2.2.2.1, ?_, ?_, htheta.2.2.2.2.2.2.2⟩
  · constructor
    · intro h1; exact htheta.2.2.2.2.2.1.1 (sub_trans hBY2 h1)
    · intro h2
      cases hcov Y2 hY2 h2 hY2X.1 with
      | inl e => exact htheta.2.2.2.2.2.1.1 (e ▸ hBY2)
      | inr e => exact hY2X.2 e
  · constructor
    · intro h1; exact htheta.2.2.2.2.2.2.1.1 (sub_trans hBY2 h1)
    · intro h2; exact htheta.2.2.2.2.2.2.2.2 (sub_trans h2 hY2X.1)

-- Lemma 3 (bockandcalls, arXiv:2507.08353v2), returning full (Z_i, Q_i, R_i) for gap >= 2!
theorem bockandcalls_v3 {n : Nat} {F : List (SetN n)} (hsat : V3Sat F)
    {X : SetN n} (hX : X ∈ F) (hnotmin : ∃ E ∈ F, ssub E X) :
    ∃ Y ∈ F, ssub Y X ∧ (∀ D ∈ F, sub Y D → sub D X → D = Y ∨ D = X) ∧
      ((∃ r : Fin n, X = sInsert Y r ∧ Y r = false) ∨
       ((∃ r1 r2 : Fin n, Y r1 = false ∧ X r1 = true ∧ Y r2 = false ∧ X r2 = true ∧ r1 ≠ r2) ∧
        ∀ i : Fin n, Y i = false → X i = true →
          ∃ Z ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
            Z i = true ∧ sub Z (sInsert Y i) ∧
            ssub Z Q ∧ ssub Z R ∧ inc Q R ∧ inc Q (sInsert Y i) ∧ inc R (sInsert Y i))) := by
  by_cases hgood : ∃ Y ∈ F, ssub Y X ∧ (∀ D ∈ F, sub Y D → sub D X → D = Y ∨ D = X) ∧
      ((∃ r : Fin n, X = sInsert Y r ∧ Y r = false) ∨
       ((∃ r1 r2 : Fin n, Y r1 = false ∧ X r1 = true ∧ Y r2 = false ∧ X r2 = true ∧ r1 ≠ r2) ∧
        ∀ i : Fin n, Y i = false → X i = true →
          ∃ Z ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
            Z i = true ∧ sub Z (sInsert Y i) ∧
            ssub Z Q ∧ ssub Z R ∧ inc Q R ∧ inc Q (sInsert Y i) ∧ inc R (sInsert Y i)))
  · exact hgood
  · exfalso
    -- Every Y covered by X has a theta triple (A, B, C) with X covering B!
    have htheta_cov : ∀ Y ∈ F, ssub Y X → (∀ D ∈ F, sub Y D → sub D X → D = Y ∨ D = X) →
        ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F,
          IsTheta X Y A B C ∧ ssub B X ∧ (∀ D ∈ F, sub B D → sub D X → D = B ∨ D = X) := by
      intro Y hY hYX hcov
      obtain ⟨r1, hYr1, hXr1⟩ := ssub_exists hYX
      have h2 : ∃ r2 : Fin n, Y r2 = false ∧ X r2 = true ∧ r2 ≠ r1 := by
        cases gap_eq_single_or_two hYX.1 hYr1 hXr1 with
        | inl heq => exact False.elim (hgood ⟨Y, hY, hYX, hcov, Or.inl ⟨r1, heq, hYr1⟩⟩)
        | inr h => exact h
      have hnot_all : ¬ ∀ i : Fin n, Y i = false → X i = true →
          ∃ Z ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
            Z i = true ∧ sub Z (sInsert Y i) ∧
            ssub Z Q ∧ ssub Z R ∧ inc Q R ∧ inc Q (sInsert Y i) ∧ inc R (sInsert Y i) := by
        intro hall
        obtain ⟨r2, hYr2, hXr2, hne⟩ := h2
        exact hgood ⟨Y, hY, hYX, hcov, Or.inr ⟨⟨r1, r2, hYr1, hXr1, hYr2, hXr2, hne.symm⟩, hall⟩⟩
      have hex_bad : ∃ i : Fin n, Y i = false ∧ X i = true ∧
          ¬ ∃ Z ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
            Z i = true ∧ sub Z (sInsert Y i) ∧
            ssub Z Q ∧ ssub Z R ∧ inc Q R ∧ inc Q (sInsert Y i) ∧ inc R (sInsert Y i) := by
        by_cases hh : ∃ i : Fin n, Y i = false ∧ X i = true ∧
            ¬ ∃ Z ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
              Z i = true ∧ sub Z (sInsert Y i) ∧
              ssub Z Q ∧ ssub Z R ∧ inc Q R ∧ inc Q (sInsert Y i) ∧ inc R (sInsert Y i)
        · exact hh
        · exfalso; apply hnot_all; intro i hYi hXi
          by_cases hw : ∃ Z ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
              Z i = true ∧ sub Z (sInsert Y i) ∧
              ssub Z Q ∧ ssub Z R ∧ inc Q R ∧ inc Q (sInsert Y i) ∧ inc R (sInsert Y i)
          · exact hw
          · exact False.elim (hh ⟨i, hYi, hXi, hw⟩)
      obtain ⟨i, hYi, hXi, hnow⟩ := hex_bad
      have h2i : ∃ j : Fin n, Y j = false ∧ X j = true ∧ j ≠ i := by
        cases gap_eq_single_or_two hYX.1 hYi hXi with
        | inl heq => exact False.elim (hgood ⟨Y, hY, hYX, hcov, Or.inl ⟨i, heq, hYi⟩⟩)
        | inr h => exact h
      rcases lemma2_v3_gap2 hsat hX hY hYX hcov hYi hXi h2i with hw | ⟨A, hA, B, hB, C, hC, hth⟩
      · exact False.elim (hnow hw)
      · obtain ⟨Y2, hY2, hY2X, hcov2, hth2⟩ := prop3_v3 hB hcov hth
        exact ⟨A, hA, Y2, hY2, C, hC, hth2, hY2X, hcov2⟩
    -- Pick a covering child Y maximizing |C| among all theta triples (A, B, C) with X covering B!
    let cands := F.filter (fun C => decide (∃ Y ∈ F, ssub Y X ∧
      (∀ D ∈ F, sub Y D → sub D X → D = Y ∨ D = X) ∧
      ∃ A ∈ F, ∃ B ∈ F, IsTheta X Y A B C ∧ ssub B X ∧
        (∀ D ∈ F, sub B D → sub D X → D = B ∨ D = X)))
    have hcands_ne : cands ≠ [] := by
      obtain ⟨E, hE, hEX⟩ := hnotmin
      obtain ⟨Y0, hY0, _, hY0X, hcov0⟩ := exists_covered_by hE hEX
      obtain ⟨A0, hA0, B0, hB0, C0, hC0, hth0, hB0X, hcovB0⟩ := htheta_cov Y0 hY0 hY0X hcov0
      have hm : C0 ∈ cands := List.mem_filter.mpr ⟨hC0, decide_eq_true ⟨Y0, hY0, hY0X, hcov0, A0, hA0, B0, hB0, hth0, hB0X, hcovB0⟩⟩
      intro e; rw [e] at hm; cases hm
    have hmax_card : ∀ l : List (SetN n), l ≠ [] → ∃ m ∈ l, ∀ z ∈ l, sCard z ≤ sCard m := by
      intro l; induction l with
      | nil => intro h; exact False.elim (h rfl)
      | cons a as ih =>
        intro _
        cases as with
        | nil => exact ⟨a, List.mem_cons_self .., fun z hz => by
            cases List.mem_cons.mp hz with | inl e => subst e; exact Nat.le_refl _ | inr h => cases h⟩
        | cons b bs =>
          obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil b bs)
          by_cases h : sCard m ≤ sCard a
          · refine ⟨a, List.mem_cons_self .., fun z hz => ?_⟩
            cases List.mem_cons.mp hz with
            | inl e => subst e; exact Nat.le_refl _
            | inr h' => exact Nat.le_trans (hle z h') h
          · refine ⟨m, List.mem_cons_of_mem a hm, fun z hz => ?_⟩
            cases List.mem_cons.mp hz with
            | inl e => subst e; omega
            | inr h' => exact hle z h'
    obtain ⟨CY, hCY_c, hCY_max⟩ := hmax_card cands hcands_ne
    have hCY_F := (List.mem_filter.mp hCY_c).1
    obtain ⟨Y, hY, hYX, hcovY, AY, hAY, BY, hBY, hthY, hBYX, hcovBY⟩ := of_decide_eq_true (List.mem_filter.mp hCY_c).2
    obtain ⟨A', hA', B', hB', C', hC', hth', hB'X, hcovB'⟩ := htheta_cov BY hBY hBYX hcovBY
    have hC'_c : C' ∈ cands := List.mem_filter.mpr ⟨hC', decide_eq_true ⟨BY, hBY, hBYX, hcovBY, A', hA', B', hB', hth', hB'X, hcovB'⟩⟩
    have hC'_le : sCard C' ≤ sCard CY := hCY_max C' hC'_c
    have hCY_inc_C' : inc CY C' := by
      constructor
      · intro hsub
        cases eq_or_ssub_of_sub hsub with
        | inl e => exact hthY.2.2.2.2.2.2.1.1 (e ▸ hth'.2.2.2.2.1.1)
        | inr hs => have := sCard_lt_of_ssub hs; omega
      · intro hsub
        exact hthY.2.2.2.2.2.2.1.1 (sub_trans hth'.2.2.2.2.1.1 hsub)
    have hAY_CY : ssub AY CY := ssub_trans hthY.1 hthY.2.2.2.2.1
    have hAY_X : ssub AY X := ssub_trans hthY.1 hthY.2.1
    have hAY_C' : ssub AY C' := ssub_trans hthY.2.2.1 hth'.2.2.2.2.1
    exact hsat.2.1 AY hAY X hX CY hCY_F C' hC'
      ⟨hAY_X, hAY_CY, hAY_C', hthY.2.2.2.2.2.2.2, hth'.2.2.2.2.2.2.2, hCY_inc_C'⟩

-- ============================================================================
-- Section 5: Proof of sat*(n, V_3) >= n + 2 for all n >= 2 (and >= 2n if empty ∈ F)
-- ============================================================================

-- Lemma 5 (arXiv:2507.08353v2): for any inclusion-minimal S in F and j in S,
-- S \ {j} creates a V_3 in F ∪ {S \ {j}} with S \ {j} at bottom.
theorem lemma5_v3 {n : Nat} {F : List (SetN n)} (hsat : V3Sat F)
    {S : SetN n} (hSmin : ∀ E ∈ F, ¬ ssub E S) {j : Fin n} (hSj : S j = true) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, isV3 (sErase S j) A B C := by
  have hX_not : sErase S j ∉ F := fun hm => hSmin (sErase S j) hm (ssub_erase hSj)
  rcases v3_of_add hsat.2.1 hsat.2.2 hX_not with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, ha, _, _, _, _, hv⟩
  · exact ⟨b, hb, c, hc, d, hd, hv⟩
  · exact False.elim (hSmin a ha (ssub_trans hv.1 (ssub_erase hSj)))

-- Covering chain record from [n] down to an inclusion-minimal S in F.
structure V3ChainRec {n : Nat} (F : List (SetN n)) where
  S : SetN n
  hS_F : S ∈ F
  hS_min : ∀ E ∈ F, ¬ ssub E S
  chain : List (SetN n)
  hchain_nd : chain.Nodup
  hchain_sub : ∀ X ∈ chain, X ∈ F
  hchain_chain : IsChain chain
  hS_chain : S ∈ chain
  hchain_ge_S : ∀ X ∈ chain, sub S X
  isBig : Fin n → Bool
  Xbot : Fin n → SetN n
  Xtop : Fin n → SetN n
  Z : Fin n → SetN n
  Q : Fin n → SetN n
  R : Fin n → SetN n
  hbot_chain : ∀ i : Fin n, S i = false → Xbot i ∈ chain
  htop_chain : ∀ i : Fin n, S i = false → Xtop i ∈ chain
  hstep_ssub : ∀ i : Fin n, S i = false → ssub (Xbot i) (Xtop i)
  hstep_cov : ∀ i : Fin n, S i = false → ∀ D ∈ F, sub (Xbot i) D → sub D (Xtop i) → D = Xbot i ∨ D = Xtop i
  hstep_gap : ∀ i : Fin n, S i = false → Xbot i i = false ∧ Xtop i i = true
  hZ_mem : ∀ i : Fin n, S i = false → Z i ∈ F
  hZ_i : ∀ i : Fin n, S i = false → Z i i = true
  hZ_sub : ∀ i : Fin n, S i = false → sub (Z i) (sInsert (Xbot i) i)
  hfalse_spec : ∀ i : Fin n, S i = false → isBig i = false →
    Z i = Xtop i ∧ Xtop i = sInsert (Xbot i) i
  htrue_spec : ∀ i : Fin n, S i = false → isBig i = true →
    (∃ r1 r2 : Fin n, Xbot i r1 = false ∧ Xtop i r1 = true ∧ Xbot i r2 = false ∧ Xtop i r2 = true ∧ r1 ≠ r2) ∧
    Q i ∈ F ∧ R i ∈ F ∧
    ssub (Z i) (Q i) ∧ ssub (Z i) (R i) ∧ inc (Q i) (R i) ∧
    inc (Q i) (sInsert (Xbot i) i) ∧ inc (R i) (sInsert (Xbot i) i)

-- Level helper: smaller lv means higher in the chain (larger sCard (Xtop i)).
def v3Lv {n : Nat} {F : List (SetN n)} (G : V3ChainRec F) (i : Fin n) : Nat :=
  n - sCard (G.Xtop i)

theorem v3Lv_eq_iff {n : Nat} {F : List (SetN n)} (G : V3ChainRec F)
    {i j : Fin n} (hi : G.S i = false) (hj : G.S j = false) (heq : v3Lv G i = v3Lv G j) :
    G.Xbot i = G.Xbot j ∧ G.Xtop i = G.Xtop j := by
  have hci := sCard_le_n (G.Xtop i)
  have hcj := sCard_le_n (G.Xtop j)
  have hcard : sCard (G.Xtop i) = sCard (G.Xtop j) := by dsimp only [v3Lv] at heq; omega
  have htop : G.Xtop i = G.Xtop j := by
    cases G.hchain_chain _ (G.htop_chain i hi) _ (G.htop_chain j hj) with
    | inl h =>
      cases eq_or_ssub_of_sub h with
      | inl e => exact e
      | inr hs => have := sCard_lt_of_ssub hs; omega
    | inr h =>
      cases eq_or_ssub_of_sub h with
      | inl e => exact e.symm
      | inr hs => have := sCard_lt_of_ssub hs; omega
  have hbot : G.Xbot i = G.Xbot j := by
    cases G.hchain_chain _ (G.hbot_chain i hi) _ (G.hbot_chain j hj) with
    | inl h =>
      cases eq_or_ssub_of_sub h with
      | inl e => exact e
      | inr hs =>
        cases G.hstep_cov i hi _ (G.hchain_sub _ (G.hbot_chain j hj)) hs.1 (htop.symm ▸ (G.hstep_ssub j hj).1) with
        | inl e => exact False.elim (hs.2 e.symm)
        | inr e => exact False.elim ((G.hstep_ssub j hj).2 (htop.symm ▸ e))
    | inr h =>
      cases eq_or_ssub_of_sub h with
      | inl e => exact e.symm
      | inr hs =>
        cases G.hstep_cov j hj _ (G.hchain_sub _ (G.hbot_chain i hi)) hs.1 (htop ▸ (G.hstep_ssub i hi).1) with
        | inl e => exact False.elim (hs.2 e.symm)
        | inr e => exact False.elim ((G.hstep_ssub i hi).2 (htop ▸ e))
  exact ⟨hbot, htop⟩

theorem v3Lv_lt_sub {n : Nat} {F : List (SetN n)} (G : V3ChainRec F)
    {i j : Fin n} (hi : G.S i = false) (hj : G.S j = false) (hlt : v3Lv G i < v3Lv G j) :
    sub (G.Xtop j) (G.Xbot i) := by
  have hci := sCard_le_n (G.Xtop i)
  have hcj := sCard_le_n (G.Xtop j)
  have hcard : sCard (G.Xtop j) < sCard (G.Xtop i) := by dsimp only [v3Lv] at hlt; omega
  have htop_ss : ssub (G.Xtop j) (G.Xtop i) := by
    cases G.hchain_chain _ (G.htop_chain j hj) _ (G.htop_chain i hi) with
    | inl h => exact ⟨h, fun e => by rw [e] at hcard; omega⟩
    | inr h => have := sCard_le_of_sub h; omega
  cases G.hchain_chain _ (G.hbot_chain i hi) _ (G.htop_chain j hj) with
  | inr h => exact h
  | inl h =>
    cases G.hstep_cov i hi _ (G.hchain_sub _ (G.htop_chain j hj)) h htop_ss.1 with
    | inl e => exact e.symm ▸ sub_refl _
    | inr e => exact False.elim (htop_ss.2 e)

theorem v3_Z_inj {n : Nat} {F : List (SetN n)} (G : V3ChainRec F)
    {i j : Fin n} (hi : G.S i = false) (hj : G.S j = false) (heq : G.Z i = G.Z j) : i = j := by
  have haux : ∀ a b : Fin n, G.S a = false → G.S b = false → G.Z a = G.Z b → v3Lv G a ≤ v3Lv G b → a = b := by
    intro a b ha hb hZ hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heql
    · have hsub_b := v3Lv_lt_sub G ha hb hlt
      have ha_Z : G.Z b a = true := hZ ▸ G.hZ_i a ha
      have ha_ins := G.hZ_sub b hb a ha_Z
      by_cases hab : a = b
      · exact hab
      · simp [sInsert, hab] at ha_ins
        have ha_top : G.Xtop b a = true := (G.hstep_ssub b hb).1 a ha_ins
        have ha_bot : G.Xbot a a = true := hsub_b a ha_top
        rw [(G.hstep_gap a ha).1] at ha_bot; cases ha_bot
    · have ⟨hbot, _⟩ := v3Lv_eq_iff G ha hb heql
      have ha_Z : G.Z b a = true := hZ ▸ G.hZ_i a ha
      have ha_ins := G.hZ_sub b hb a ha_Z
      by_cases hab : a = b
      · exact hab
      · simp [sInsert, hab] at ha_ins
        rw [← hbot, (G.hstep_gap a ha).1] at ha_ins; cases ha_ins
  rcases Nat.le_total (v3Lv G i) (v3Lv G j) with hle | hle
  · exact haux i j hi hj heq hle
  · exact (haux j i hj hi heq.symm hle).symm

-- Complete clean version of build_v3_chain also returning X ∈ ch!
theorem build_v3_chain_ok {n : Nat} {F : List (SetN n)} (hsat : V3Sat F) :
    Nonempty (V3ChainRec F) := by
  have hfull := full_mem_of_v3Sat hsat
  suffices hbuild : ∀ (k : Nat) (X : SetN n), X ∈ F → sCard X ≤ k →
      ∃ (S : SetN n) (ch : List (SetN n))
        (isBig : Fin n → Bool) (Xbot Xtop Z Q R : Fin n → SetN n),
        S ∈ F ∧ (∀ E ∈ F, ¬ ssub E S) ∧
        ch.Nodup ∧ (∀ Y ∈ ch, Y ∈ F) ∧ IsChain ch ∧ S ∈ ch ∧ X ∈ ch ∧
        (∀ Y ∈ ch, sub S Y) ∧ (∀ Y ∈ ch, sub Y X) ∧
        (∀ i : Fin n, S i = false → X i = true →
          Xbot i ∈ ch ∧ Xtop i ∈ ch ∧ ssub (Xbot i) (Xtop i) ∧
          (∀ D ∈ F, sub (Xbot i) D → sub D (Xtop i) → D = Xbot i ∨ D = Xtop i) ∧
          Xbot i i = false ∧ Xtop i i = true ∧
          Z i ∈ F ∧ Z i i = true ∧ sub (Z i) (sInsert (Xbot i) i) ∧
          (isBig i = false → Z i = Xtop i ∧ Xtop i = sInsert (Xbot i) i) ∧
          (isBig i = true →
            (∃ r1 r2 : Fin n, Xbot i r1 = false ∧ Xtop i r1 = true ∧ Xbot i r2 = false ∧ Xtop i r2 = true ∧ r1 ≠ r2) ∧
            Q i ∈ F ∧ R i ∈ F ∧
            ssub (Z i) (Q i) ∧ ssub (Z i) (R i) ∧ inc (Q i) (R i) ∧
            inc (Q i) (sInsert (Xbot i) i) ∧ inc (R i) (sInsert (Xbot i) i))) by
    obtain ⟨S, ch, isBig, Xbot, Xtop, Z, Q, R,
      hSF, hSmin, hnd, hsub, hch, hSch, _, hge, _, hspec⟩ := hbuild n (sFull n) hfull (sCard_le_n _)
    exact ⟨{
      S := S, hS_F := hSF, hS_min := hSmin,
      chain := ch, hchain_nd := hnd, hchain_sub := hsub,
      hchain_chain := hch, hS_chain := hSch, hchain_ge_S := hge,
      isBig := isBig, Xbot := Xbot, Xtop := Xtop, Z := Z, Q := Q, R := R,
      hbot_chain := fun i hi => (hspec i hi rfl).1,
      htop_chain := fun i hi => (hspec i hi rfl).2.1,
      hstep_ssub := fun i hi => (hspec i hi rfl).2.2.1,
      hstep_cov := fun i hi => (hspec i hi rfl).2.2.2.1,
      hstep_gap := fun i hi => ⟨(hspec i hi rfl).2.2.2.2.1, (hspec i hi rfl).2.2.2.2.2.1⟩,
      hZ_mem := fun i hi => (hspec i hi rfl).2.2.2.2.2.2.1,
      hZ_i := fun i hi => (hspec i hi rfl).2.2.2.2.2.2.2.1,
      hZ_sub := fun i hi => (hspec i hi rfl).2.2.2.2.2.2.2.2.1,
      hfalse_spec := fun i hi => (hspec i hi rfl).2.2.2.2.2.2.2.2.2.1,
      htrue_spec := fun i hi => (hspec i hi rfl).2.2.2.2.2.2.2.2.2.2
    }⟩
  intro k; induction k with
  | zero =>
    intro X hX hle
    have hXmin : ∀ E ∈ F, ¬ ssub E X := fun E _ hs => by have := sCard_lt_of_ssub hs; omega
    refine ⟨X, [X], fun _ => false, fun _ => X, fun _ => X, fun _ => X, fun _ => X, fun _ => X,
      hX, hXmin, nodup_singleton X,
      fun Y hY => (List.mem_singleton.mp hY) ▸ hX,
      fun a ha b hb => by rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]; exact comp_refl _,
      List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl,
      fun Y hY => (List.mem_singleton.mp hY) ▸ sub_refl X,
      fun Y hY => (List.mem_singleton.mp hY) ▸ sub_refl X,
      fun i hi hXi => by rw [hi] at hXi; cases hXi⟩
  | succ k ih =>
    intro X hX hle
    by_cases hXmin : ∀ E ∈ F, ¬ ssub E X
    · refine ⟨X, [X], fun _ => false, fun _ => X, fun _ => X, fun _ => X, fun _ => X, fun _ => X,
        hX, hXmin, nodup_singleton X,
        fun Y hY => (List.mem_singleton.mp hY) ▸ hX,
        fun a ha b hb => by rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]; exact comp_refl _,
        List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl,
        fun Y hY => (List.mem_singleton.mp hY) ▸ sub_refl X,
        fun Y hY => (List.mem_singleton.mp hY) ▸ sub_refl X,
        fun i hi hXi => by rw [hi] at hXi; cases hXi⟩
    · have hnotmin : ∃ E ∈ F, ssub E X := by
        by_cases hh : ∃ E ∈ F, ssub E X
        · exact hh
        · exfalso; apply hXmin; intro E hE hs; exact hh ⟨E, hE, hs⟩
      obtain ⟨Y, hYF, hYX, hcov, hstep⟩ := bockandcalls_v3 hsat hX hnotmin
      have hlt := sCard_lt_of_ssub hYX
      obtain ⟨S, ch, isBig', Xbot', Xtop', Z', Q', R',
        hSF, hSmin, hnd', hsub', hch', hSch', hYch', hge', hle', hspec'⟩ := ih Y hYF (by omega)
      have hX_not_ch : X ∉ ch := fun hm => hYX.2 (sub_antisymm hYX.1 (hle' X hm))
      have hnd : (X :: ch).Nodup := List.nodup_cons.mpr ⟨hX_not_ch, hnd'⟩
      have hsub : ∀ W ∈ X :: ch, W ∈ F := fun W hW =>
        (List.mem_cons.mp hW).elim (fun e => e ▸ hX) (hsub' W)
      have hch : IsChain (X :: ch) := fun a ha b hb => by
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact comp_refl _
        · exact Or.inr (sub_trans (hle' b hb') hYX.1)
        · exact Or.inl (sub_trans (hle' a ha') hYX.1)
        · exact hch' a ha' b hb'
      have hS_le_Y : sub S Y := hge' Y hYch'
      have hge : ∀ W ∈ X :: ch, sub S W := fun W hW =>
        (List.mem_cons.mp hW).elim (fun e => e ▸ sub_trans hS_le_Y hYX.1) (hge' W)
      have hle_X : ∀ W ∈ X :: ch, sub W X := fun W hW =>
        (List.mem_cons.mp hW).elim (fun e => e ▸ sub_refl X) (fun hm => sub_trans (hle' W hm) hYX.1)
      cases hstep with
      | inl hsingle =>
        obtain ⟨r, hXr, hYr⟩ := hsingle
        let isBig : Fin n → Bool := fun i => if Y i = false then false else isBig' i
        let Xbot : Fin n → SetN n := fun i => if Y i = false then Y else Xbot' i
        let Xtop : Fin n → SetN n := fun i => if Y i = false then X else Xtop' i
        let Z : Fin n → SetN n := fun i => if Y i = false then X else Z' i
        let Q : Fin n → SetN n := fun i => if Y i = false then X else Q' i
        let R : Fin n → SetN n := fun i => if Y i = false then X else R' i
        refine ⟨S, X :: ch, isBig, Xbot, Xtop, Z, Q, R,
          hSF, hSmin, hnd, hsub, hch, List.mem_cons_of_mem _ hSch', List.mem_cons_self .., hge, hle_X, ?_⟩
        intro i hi hXi
        by_cases hYi : Y i = false
        · have hir : i = r := by
            by_cases hne : i = r
            · exact hne
            · exfalso
              have := congrFun hXr i; simp [sInsert, hne] at this; rw [hXi, hYi] at this; cases this
          subst hir
          simp only [isBig, Xbot, Xtop, Z, Q, R, ite_eq_left hYi]
          refine ⟨List.mem_cons_of_mem _ hYch', List.mem_cons_self .., hYX, hcov, hYr, hXi,
            hX, hXi, hXr ▸ sub_refl _, fun _ => ⟨trivial, hXr⟩, fun h => by cases h⟩
        · have hYt : Y i = true := by cases hv : Y i <;> simp_all
          simp only [isBig, Xbot, Xtop, Z, Q, R, ite_eq_right hYi]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hspec' i hi hYt
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      | inr hbig =>
        obtain ⟨h2, hwit⟩ := hbig
        let isBig : Fin n → Bool := fun i => if Y i = false then true else isBig' i
        let Xbot : Fin n → SetN n := fun i => if Y i = false then Y else Xbot' i
        let Xtop : Fin n → SetN n := fun i => if Y i = false then X else Xtop' i
        let Z : Fin n → SetN n := fun i =>
          if h : Y i = false ∧ X i = true then Classical.choose (hwit i h.1 h.2) else Z' i
        let Q : Fin n → SetN n := fun i =>
          if h : Y i = false ∧ X i = true then Classical.choose (Classical.choose_spec (hwit i h.1 h.2)).2 else Q' i
        let R : Fin n → SetN n := fun i =>
          if h : Y i = false ∧ X i = true then Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit i h.1 h.2)).2).2 else R' i
        refine ⟨S, X :: ch, isBig, Xbot, Xtop, Z, Q, R,
          hSF, hSmin, hnd, hsub, hch, List.mem_cons_of_mem _ hSch', List.mem_cons_self .., hge, hle_X, ?_⟩
        intro i hi hXi
        by_cases hYi : Y i = false
        · have hpair : Y i = false ∧ X i = true := ⟨hYi, hXi⟩
          have hspecZ := Classical.choose_spec (hwit i hYi hXi)
          have hspecQ := Classical.choose_spec hspecZ.2
          have hspecR := Classical.choose_spec hspecQ.2
          have hZeq : Z i = Classical.choose (hwit i hYi hXi) := dite_eq_left hpair
          have hQeq : Q i = Classical.choose hspecZ.2 := dite_eq_left hpair
          have hReq : R i = Classical.choose hspecQ.2 := dite_eq_left hpair
          simp only [isBig, Xbot, Xtop, ite_eq_left hYi]
          rw [hZeq, hQeq, hReq]
          exact ⟨List.mem_cons_of_mem _ hYch', List.mem_cons_self .., hYX, hcov, hYi, hXi,
            hspecZ.1, hspecR.2.1, hspecR.2.2.1,
            (fun h => by cases h),
            fun _ => ⟨h2, hspecQ.1, hspecR.1, hspecR.2.2.2.1, hspecR.2.2.2.2.1,
              hspecR.2.2.2.2.2.1, hspecR.2.2.2.2.2.2.1, hspecR.2.2.2.2.2.2.2⟩⟩
        · have hYt : Y i = true := by cases hv : Y i <;> simp_all
          have hnot : ¬ (Y i = false ∧ X i = true) := fun ⟨hf, _⟩ => hYi hf
          simp only [isBig, Xbot, Xtop, ite_eq_right hYi]
          dsimp only [Z, Q, R]
          rw [dite_eq_right hnot, dite_eq_right hnot, dite_eq_right hnot]
          obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hspec' i hi hYt
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2', h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

-- Helper: any Z_i with isBig i = true is NOT in G.chain!
theorem v3_big_Z_not_chain {n : Nat} {F : List (SetN n)} (G : V3ChainRec F)
    {i : Fin n} (hi : G.S i = false) (hb : G.isBig i = true) : G.Z i ∉ G.chain := by
  intro hm
  obtain ⟨⟨r1, r2, hbr1, htr1, hbr2, htr2, hne⟩, _⟩ := G.htrue_spec i hi hb
  cases G.hchain_chain _ hm _ (G.hbot_chain i hi) with
  | inl h =>
    have hbot_i := h i (G.hZ_i i hi)
    rw [(G.hstep_gap i hi).1] at hbot_i; cases hbot_i
  | inr h =>
    cases G.hchain_chain _ hm _ (G.htop_chain i hi) with
    | inr h2 =>
      have r_diff : r1 ≠ i ∨ r2 ≠ i := by
        by_cases h1 : r1 = i
        · right; intro h2'; exact hne (h1.trans h2'.symm)
        · left; exact h1
      cases r_diff with
      | inl hr1 =>
        have hz := G.hZ_sub i hi r1 (h2 r1 htr1)
        simp [sInsert, hr1] at hz; rw [hbr1] at hz; cases hz
      | inr hr2 =>
        have hz := G.hZ_sub i hi r2 (h2 r2 htr2)
        simp [sInsert, hr2] at hz; rw [hbr2] at hz; cases hz
    | inl h2 =>
      cases G.hstep_cov i hi _ (G.hchain_sub _ hm) h h2 with
      | inl e =>
        have hZi := G.hZ_i i hi; rw [e, (G.hstep_gap i hi).1] at hZi; cases hZi
      | inr e =>
        have r_diff : r1 ≠ i ∨ r2 ≠ i := by
          by_cases h1 : r1 = i
          · right; intro h2'; exact hne (h1.trans h2'.symm)
          · left; exact h1
        cases r_diff with
        | inl hr1 =>
          have hz := G.hZ_sub i hi r1 (e ▸ htr1)
          simp [sInsert, hr1] at hz; rw [hbr1] at hz; cases hz
        | inr hr2 =>
          have hz := G.hZ_sub i hi r2 (e ▸ htr2)
          simp [sInsert, hr2] at hz; rw [hbr2] at hz; cases hz

-- Helper: any Xtop i0 with isBig i0 = true is NOT in Zset!
theorem v3_big_Xtop_not_Z {n : Nat} {F : List (SetN n)} (G : V3ChainRec F)
    {i0 i : Fin n} (hi0 : G.S i0 = false) (hb0 : G.isBig i0 = true)
    (hi : G.S i = false) : G.Xtop i0 ≠ G.Z i := by
  intro heq
  obtain ⟨⟨r1, r2, hbr1, htr1, hbr2, htr2, hne⟩, _⟩ := G.htrue_spec i0 hi0 hb0
  rcases Nat.lt_trichotomy (v3Lv G i) (v3Lv G i0) with hlt | hlv | hgt
  · have hsub := v3Lv_lt_sub G hi hi0 hlt
    have hi_bot := hsub i (heq.symm ▸ G.hZ_i i hi)
    rw [(G.hstep_gap i hi).1] at hi_bot; cases hi_bot
  · have ⟨hbot, htop⟩ := v3Lv_eq_iff G hi hi0 hlv
    have r_diff : r1 ≠ i ∨ r2 ≠ i := by
      by_cases h1 : r1 = i
      · right; intro h2; exact hne (h1.trans h2.symm)
      · left; exact h1
    cases r_diff with
    | inl hr1 =>
      have hz := G.hZ_sub i hi r1 (heq ▸ htr1)
      simp [sInsert, hr1] at hz; rw [hbot, hbr1] at hz; cases hz
    | inr hr2 =>
      have hz := G.hZ_sub i hi r2 (heq ▸ htr2)
      simp [sInsert, hr2] at hz; rw [hbot, hbr2] at hz; cases hz
  · have hsub := v3Lv_lt_sub G hi0 hi hgt
    have r_diff : r1 ≠ i ∨ r2 ≠ i := by
      by_cases h1 : r1 = i
      · right; intro h2; exact hne (h1.trans h2.symm)
      · left; exact h1
    cases r_diff with
    | inl hr1 =>
      have hz := G.hZ_sub i hi r1 (heq ▸ htr1)
      simp [sInsert, hr1] at hz
      have := hsub r1 ((G.hstep_ssub i hi).1 r1 hz)
      rw [hbr1] at this; cases this
    | inr hr2 =>
      have hz := G.hZ_sub i hi r2 (heq ▸ htr2)
      simp [sInsert, hr2] at hz
      have := hsub r2 ((G.hstep_ssub i hi).1 r2 hz)
      rw [hbr2] at this; cases this

-- Main empty-free bound: if empty ∉ F and V3Sat F on n >= 2, then |F| >= n + 2!
theorem no_empty_v3Sat_ge_n_add_2 {n : Nat} {F : List (SetN n)} (hn : 2 ≤ n)
    (hsat : V3Sat F) (he : sEmpty n ∉ F) : n + 2 ≤ F.length := by
  obtain ⟨G⟩ := build_v3_chain_ok hsat
  let S := G.S
  have hS_ne : S ≠ sEmpty n := fun eq => he (eq ▸ G.hS_F)
  let Slist := (List.finRange n).filter (fun j => S j)
  let Olist := (List.finRange n).filter (fun i => Bool.not (S i))
  have hSlist_nd : Slist.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
  have hOlist_nd : Olist.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
  have hSlist_len : Slist.length = sCard S := memList_length_eq_sCard S
  have hOlist_len : Olist.length + sCard S = n := complList_length S
  have hSlist_mem : ∀ j ∈ Slist, S j = true := fun j hj => (List.mem_filter.mp hj).2
  have hOlist_mem : ∀ i ∈ Olist, S i = false := fun i hi => by
    have := (List.mem_filter.mp hi).2; cases h : S i <;> simp_all
  have hs_pos : 1 ≤ sCard S := by
    by_cases hz : sCard S = 0
    · exact False.elim (hS_ne (sCard_eq_zero_iff.mp hz))
    · omega
  let Zlist := Olist.map G.Z
  have hZlist_nd : Zlist.Nodup := by
    suffices h : ∀ l : List (Fin n), l.Nodup → (∀ i ∈ l, S i = false) → (l.map G.Z).Nodup from
      h Olist hOlist_nd hOlist_mem
    intro l hl hm; induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hl
      refine List.nodup_cons.mpr ⟨?_, ih has (fun i hi => hm i (List.mem_cons_of_mem a hi))⟩
      intro hmem; obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
      exact han (v3_Z_inj G (hm j (List.mem_cons_of_mem a hj)) (hm a (List.mem_cons_self ..)) heq ▸ hj)
  have hZlist_len : Zlist.length = Olist.length := List.length_map ..
  have hZlist_sub : ∀ W ∈ Zlist, W ∈ F := fun W hW => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hW; exact G.hZ_mem i (hOlist_mem i hi)
  have hS_not_Z : S ∉ Zlist := fun hm => by
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
    have hZi := G.hZ_i i (hOlist_mem i hi)
    rw [heq] at hZi
    have hSi : G.S i = false := hOlist_mem i hi
    change G.S i = true at hZi
    rw [hSi] at hZi; cases hZi
  -- For every j ∈ Slist, find W_j ∈ F with diffSingle S W_j j AND W_j ∉ Zlist!
  have hW_ex : ∀ j ∈ Slist, ∃ W ∈ F, diffSingle S W j ∧ W ∉ Zlist := by
    intro j hj
    have hSj := hSlist_mem j hj
    let hits := Olist.filter (fun i => decide (diffSingle S (G.Z i) j))
    by_cases hhit : hits = []
    · -- S_free: pick any witness from lemma5_v3!
      obtain ⟨A, hAF, B, hBF, C, hCF, hv⟩ := lemma5_v3 hsat G.hS_min hSj
      have hpick : ∃ W ∈ F, diffSingle S W j := by
        by_cases hAj : A j = false
        · exact ⟨A, hAF, diffSingle_of_inc_erase_sub (by
            constructor
            · intro h; have := h j hSj; rw [hAj] at this; cases this
            · intro h; have := hv.1.1; exact hv.1.2 (sub_antisymm hv.1.1 (sub_erase_of_sub_false h hAj))) hv.1.1⟩
        · by_cases hBj : B j = false
          · exact ⟨B, hBF, diffSingle_of_inc_erase_sub (by
              constructor
              · intro h; have := h j hSj; rw [hBj] at this; cases this
              · intro h; exact hv.2.1.2 (sub_antisymm hv.2.1.1 (sub_erase_of_sub_false h hBj))) hv.2.1.1⟩
          · by_cases hCj : C j = false
            · exact ⟨C, hCF, diffSingle_of_inc_erase_sub (by
                constructor
                · intro h; have := h j hSj; rw [hCj] at this; cases this
                · intro h; exact hv.2.2.1.2 (sub_antisymm hv.2.2.1.1 (sub_erase_of_sub_false h hCj))) hv.2.2.1.1⟩
            · exfalso
              have hAt : A j = true := by cases h : A j <;> simp_all
              have hBt : B j = true := by cases h : B j <;> simp_all
              have hCt : C j = true := by cases h : C j <;> simp_all
              have hSA : ssub S A := ⟨sub_of_erase_sub_true hv.1.1 hAt, fun e => hv.2.2.2.1.1 (e ▸ sub_of_erase_sub_true hv.2.1.1 hBt)⟩
              have hSB : ssub S B := ⟨sub_of_erase_sub_true hv.2.1.1 hBt, fun e => hv.2.2.2.1.2 (e ▸ hSA.1)⟩
              have hSC : ssub S C := ⟨sub_of_erase_sub_true hv.2.2.1.1 hCt, fun e => hv.2.2.2.2.1.2 (e ▸ hSA.1)⟩
              exact hsat.2.1 S G.hS_F A hAF B hBF C hCF ⟨hSA, hSB, hSC, hv.2.2.2⟩
      obtain ⟨W, hWF, hWd⟩ := hpick
      refine ⟨W, hWF, hWd, fun hm => ?_⟩
      obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
      have hih : i ∈ hits := List.mem_filter.mpr ⟨hi, decide_eq_true (heq ▸ hWd)⟩
      rw [hhit] at hih; cases hih
    · -- S_hit: choose i* ∈ hits minimizing v3Lv G i*!
      have hmin_lv : ∀ l : List (Fin n), l ≠ [] → ∃ m ∈ l, ∀ i ∈ l, v3Lv G m ≤ v3Lv G i := by
        intro l; induction l with
        | nil => intro h; exact False.elim (h rfl)
        | cons a as ih =>
          intro _
          cases as with
          | nil => exact ⟨a, List.mem_cons_self .., fun i hi => by
              cases List.mem_cons.mp hi with | inl e => subst e; exact Nat.le_refl _ | inr h => cases h⟩
          | cons b bs =>
            obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil b bs)
            by_cases h : v3Lv G a ≤ v3Lv G m
            · refine ⟨a, List.mem_cons_self .., fun i hi => ?_⟩
              cases List.mem_cons.mp hi with
              | inl e => subst e; exact Nat.le_refl _
              | inr h' => exact Nat.le_trans h (hle i h')
            · refine ⟨m, List.mem_cons_of_mem a hm, fun i hi => ?_⟩
              cases List.mem_cons.mp hi with
              | inl e => subst e; omega
              | inr h' => exact hle i h'
      obtain ⟨istar, hist_h, hist_min⟩ := hmin_lv hits hhit
      have hist_O : istar ∈ Olist := (List.mem_filter.mp hist_h).1
      have hist_f : S istar = false := hOlist_mem istar hist_O
      have hist_d : diffSingle S (G.Z istar) j := of_decide_eq_true (List.mem_filter.mp hist_h).2
      have hist_big : G.isBig istar = true := by
        cases hb : G.isBig istar
        · exfalso
          have ⟨hZeq, _⟩ := G.hfalse_spec istar hist_f hb
          have hj_Z : G.Z istar j = true := hZeq ▸ G.hchain_ge_S _ (G.htop_chain istar hist_f) j hSj
          rw [hist_d.2.1] at hj_Z; cases hj_Z
        · rfl
      obtain ⟨_, hQF, hRF, hZQ, hZR, hQR, hQinc, hRinc⟩ := G.htrue_spec istar hist_f hist_big
      -- Not both Q and R can contain j (else {S, Q, R, Xbot istar} is a V_3 in F)!
      have hnot_both_j : ¬ (G.Q istar j = true ∧ G.R istar j = true) := by
        intro ⟨hQj, hRj⟩
        have hSQ : sub S (G.Q istar) := fun k hk => by
          by_cases hkj : k = j
          · exact hkj ▸ hQj
          · exact hZQ.1 k (hist_d.2.2 k hk hkj)
        have hSR : sub S (G.R istar) := fun k hk => by
          by_cases hkj : k = j
          · exact hkj ▸ hRj
          · exact hZR.1 k (hist_d.2.2 k hk hkj)
        have hSbot : sub S (G.Xbot istar) := G.hchain_ge_S _ (G.hbot_chain istar hist_f)
        have hiQ : G.Q istar istar = true := hZQ.1 istar (G.hZ_i istar hist_f)
        have hiR : G.R istar istar = true := hZR.1 istar (G.hZ_i istar hist_f)
        have hQbot : inc (G.Q istar) (G.Xbot istar) := by
          constructor
          · intro h; have := h istar hiQ; rw [(G.hstep_gap istar hist_f).1] at this; cases this
          · intro h; exact hQinc.2 (sub_insert_of_sub h hiQ)
        have hRbot : inc (G.R istar) (G.Xbot istar) := by
          constructor
          · intro h; have := h istar hiR; rw [(G.hstep_gap istar hist_f).1] at this; cases this
          · intro h; exact hRinc.2 (sub_insert_of_sub h hiR)
        exact hsat.2.1 S G.hS_F (G.Q istar) hQF (G.R istar) hRF (G.Xbot istar) (G.hchain_sub _ (G.hbot_chain istar hist_f))
          ⟨⟨hSQ, fun e => hQbot.1 (e.symm ▸ hSbot)⟩,
           ⟨hSR, fun e => hRbot.1 (e.symm ▸ hSbot)⟩,
           ⟨hSbot, fun e => hQbot.2 (e.symm ▸ hSQ)⟩,
           hQR, hQbot, hRbot⟩
      have hW_check : ∀ W ∈ F, ssub (G.Z istar) W → W j = false →
          diffSingle S W j ∧ W ∉ Zlist := by
        intro W _ hZW hWj
        have hWd : diffSingle S W j :=
          ⟨hSj, hWj, fun k hk hkj => hZW.1 k (hist_d.2.2 k hk hkj)⟩
        refine ⟨hWd, fun hm => ?_⟩
        obtain ⟨m, hmO, heq⟩ := List.mem_map.mp hm
        have hmf := hOlist_mem m hmO
        have hi_W : G.Z m istar = true := heq ▸ hZW.1 istar (G.hZ_i istar hist_f)
        rcases Nat.lt_trichotomy (v3Lv G m) (v3Lv G istar) with hlt | hlv | hgt
        · have hm_hit : m ∈ hits := List.mem_filter.mpr ⟨hmO, decide_eq_true (heq ▸ hWd)⟩
          have := hist_min m hm_hit; omega
        · have ⟨hbot, _⟩ := v3Lv_eq_iff G hmf hist_f hlv
          by_cases hmi : m = istar
          · subst hmi; exact hZW.2 heq
          · have hz := G.hZ_sub m hmf istar hi_W
            simp [sInsert, Ne.symm hmi] at hz; rw [hbot, (G.hstep_gap istar hist_f).1] at hz; cases hz
        · have hsub := v3Lv_lt_sub G hist_f hmf hgt
          have hmi : istar ≠ m := fun e => by subst e; omega
          have hz := G.hZ_sub m hmf istar hi_W
          simp [sInsert, hmi] at hz
          have := hsub istar ((G.hstep_ssub m hmf).1 istar hz)
          rw [(G.hstep_gap istar hist_f).1] at this; cases this
      by_cases hQj : G.Q istar j = false
      · obtain ⟨h1, h2⟩ := hW_check (G.Q istar) hQF hZQ hQj
        exact ⟨G.Q istar, hQF, h1, h2⟩
      · have hQt : G.Q istar j = true := by cases h : G.Q istar j <;> simp_all
        have hRj : G.R istar j = false := by
          cases h : G.R istar j
          · rfl
          · exact False.elim (hnot_both_j ⟨hQt, h⟩)
        obtain ⟨h1, h2⟩ := hW_check (G.R istar) hRF hZR hRj
        exact ⟨G.R istar, hRF, h1, h2⟩
  let Wfn : Fin n → SetN n := fun j =>
    if h : j ∈ Slist then Classical.choose (hW_ex j h) else S
  have hW_spec : ∀ j ∈ Slist, Wfn j ∈ F ∧ diffSingle S (Wfn j) j ∧ Wfn j ∉ Zlist := by
    intro j hj; simp only [Wfn, dite_eq_left hj]; exact Classical.choose_spec (hW_ex j hj)
  let Wlist := Slist.map Wfn
  have hWlist_nd : Wlist.Nodup := by
    suffices h : ∀ l : List (Fin n), l.Nodup → (∀ j ∈ l, j ∈ Slist) → (l.map Wfn).Nodup from
      h Slist hSlist_nd (fun _ h => h)
    intro l hl hm; induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hl
      refine List.nodup_cons.mpr ⟨?_, ih has (fun j hj => hm j (List.mem_cons_of_mem a hj))⟩
      intro hmem; obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
      have da := (hW_spec a (hm a (List.mem_cons_self ..))).2.1
      have dj := (hW_spec j (hm j (List.mem_cons_of_mem a hj))).2.1
      rw [heq] at dj
      exact han (diffSingle_inj dj da ▸ hj)
  have hW_disj_Z : ∀ W ∈ Wlist, W ∉ Zlist := fun W hW => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hW; exact (hW_spec j hj).2.2
  have hS_not_W : S ∉ Wlist := fun hm => by
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
    exact diffSingle_ne (hW_spec j hj).2.1 heq.symm
  -- Now exhibit 1 extra element X_extra ∈ F outside S :: Zlist ++ Wlist!
  by_cases hbig_ex : ∃ i0 ∈ Olist, G.isBig i0 = true
  · -- Case A: some gap has size >= 2 -> Xtop i0 is outside S :: Zlist ++ Wlist!
    obtain ⟨i0, hi0O, hb0⟩ := hbig_ex
    have hi0 := hOlist_mem i0 hi0O
    have hX_F := G.hchain_sub _ (G.htop_chain i0 hi0)
    have hX_ne_S : G.Xtop i0 ≠ S := fun e => by
      have := (G.hstep_gap i0 hi0).2; rw [e, hi0] at this; cases this
    have hX_not_Z : G.Xtop i0 ∉ Zlist := fun hm => by
      obtain ⟨i, hiO, heq⟩ := List.mem_map.mp hm
      exact v3_big_Xtop_not_Z G hi0 hb0 (hOlist_mem i hiO) heq.symm
    have hX_not_W : G.Xtop i0 ∉ Wlist := fun hm => by
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
      have hSj := hSlist_mem j hj
      have hXj := G.hchain_ge_S _ (G.htop_chain i0 hi0) j hSj
      rw [← heq, (hW_spec j hj).2.1.2.1] at hXj; cases hXj
    let all := G.Xtop i0 :: S :: (Zlist ++ Wlist)
    have hall_nd : all.Nodup :=
      List.nodup_cons.mpr ⟨fun hm => by
          cases List.mem_cons.mp hm with
          | inl e => exact hX_ne_S e
          | inr h' => cases List.mem_append.mp h' with
            | inl hz => exact hX_not_Z hz
            | inr hw => exact hX_not_W hw,
        List.nodup_cons.mpr ⟨fun hm => by
          cases List.mem_append.mp hm with
          | inl hz => exact hS_not_Z hz
          | inr hw => exact hS_not_W hw,
          nodup_append_disj hZlist_nd hWlist_nd (fun W hW hZ => hW_disj_Z W (by exact hZ) hW)⟩⟩
    have hall_sub : ∀ X ∈ all, X ∈ F := fun X hX => by
      cases List.mem_cons.mp hX with
      | inl e => exact e ▸ hX_F
      | inr h1 => cases List.mem_cons.mp h1 with
        | inl e => exact e ▸ G.hS_F
        | inr h2 => cases List.mem_append.mp h2 with
          | inl hz => exact hZlist_sub X hz
          | inr hw => obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw; exact (hW_spec j hj).1
    have hle := length_le_of_subset_nodup hall_nd hall_sub
    have hWlist_len : Wlist.length = Slist.length := List.length_map ..
    simp only [all, List.length_cons, List.length_append, hZlist_len, hWlist_len, hSlist_len] at hle
    omega
  · -- Case B: ALL gaps have size 1, so Zlist ⊆ G.chain and G.chain.length >= n - |S| + 1!
    have hall_false : ∀ i ∈ Olist, G.isBig i = false := fun i hi => by
      cases h : G.isBig i
      · rfl
      · exact False.elim (hbig_ex ⟨i, hi, h⟩)
    have hchain_len : n - sCard S + 1 ≤ G.chain.length := by
      have hsub : ∀ X ∈ S :: Zlist, X ∈ G.chain := fun X hX => by
        cases List.mem_cons.mp hX with
        | inl e => exact e ▸ G.hS_chain
        | inr hm =>
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
          have ⟨heq, _⟩ := G.hfalse_spec i (hOlist_mem i hi) (hall_false i hi)
          exact heq ▸ G.htop_chain i (hOlist_mem i hi)
      have hnd_SZ : (S :: Zlist).Nodup := List.nodup_cons.mpr ⟨hS_not_Z, hZlist_nd⟩
      have hle := length_le_of_subset_nodup hnd_SZ hsub
      simp only [List.length_cons, hZlist_len] at hle; omega
    have hchain_disj_W : ∀ X ∈ G.chain, X ∉ Wlist := fun X hX hm => by
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
      have hXj := G.hchain_ge_S X hX j (hSlist_mem j hj)
      rw [← heq, (hW_spec j hj).2.1.2.1] at hXj; cases hXj
    by_cases hs1 : sCard S = 1
    · -- s = 1: empty ∉ F gives an A_3 {a, b, c}; at most 1 lies in G.chain, so >= 2 lie outside G.chain!
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := empty_not_mem_gives_a3 hsat he
      have hnc : ∀ x ∈ G.chain, ∀ y ∈ G.chain, inc x y → False :=
        fun x hx y hy hxy => match G.hchain_chain x hx y hy with | Or.inl h => hxy.1 h | Or.inr h => hxy.2 h
      have htwo : ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ u ∉ G.chain ∧ v ∉ G.chain := by
        by_cases haC : a ∈ G.chain
        · have hbC : b ∉ G.chain := fun hm => hnc a haC b hm hab
          have hcC : c ∉ G.chain := fun hm => hnc a haC c hm hac
          exact ⟨b, hb, c, hc, inc_ne hbc, hbC, hcC⟩
        · by_cases hbC : b ∈ G.chain
          · have hcC : c ∉ G.chain := fun hm => hnc b hbC c hm hbc
            exact ⟨a, ha, c, hc, inc_ne hac, haC, hcC⟩
          · exact ⟨a, ha, b, hb, inc_ne hab, haC, hbC⟩
      obtain ⟨u, huF, v, hvF, huv, huC, hvC⟩ := htwo
      let all := u :: v :: G.chain
      have hall_nd : all.Nodup :=
        List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim huv huC,
          List.nodup_cons.mpr ⟨hvC, G.hchain_nd⟩⟩
      have hall_sub : ∀ X ∈ all, X ∈ F := fun X hX => by
        cases List.mem_cons.mp hX with
        | inl e => exact e ▸ huF
        | inr h1 => cases List.mem_cons.mp h1 with
          | inl e => exact e ▸ hvF
          | inr hc' => exact G.hchain_sub X hc'
      have hle := length_le_of_subset_nodup hall_nd hall_sub
      simp only [all, List.length_cons] at hle; omega
    · -- s >= 2: pick j0 ∈ S; lemma5_v3 gives A, B, C pairwise incomparable strictly above S \ {j0}.
      -- At most 1 of {A, B, C} lies in G.chain, and at most 1 lies in Wlist (only W_{j0} misses j0)!
      -- Wait: if two miss j0, the second is distinct from W_{j0} and from all W_j (j ≠ j0)!
      -- If only one misses j0, the other two contain S (so ∉ Wlist) and at most 1 is in G.chain!
      cases hS : Slist with
      | nil => rw [hS] at hSlist_len; simp at hSlist_len; omega
      | cons j0 _ =>
        have hj0 : j0 ∈ Slist := hS ▸ List.mem_cons_self ..
        have hSj0 := hSlist_mem j0 hj0
        obtain ⟨A, hAF, B, hBF, C, hCF, hv⟩ := lemma5_v3 hsat G.hS_min hSj0
        have hnc : ∀ x ∈ G.chain, ∀ y ∈ G.chain, inc x y → False :=
          fun x hx y hy hxy => match G.hchain_chain x hx y hy with | Or.inl h => hxy.1 h | Or.inr h => hxy.2 h
        have hnot_other_W : ∀ X, ssub (sErase S j0) X → X ∈ Wlist → X = Wfn j0 := by
          intro X hSX hm
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
          have hjj0 : j = j0 := by
            by_cases hne : j = j0
            · exact hne
            · exfalso
              have hSj := hSlist_mem j hj
              have hXj := hSX.1 j (by simp [sErase, hne, hSj])
              rw [(hW_spec j hj).2.1.2.1] at hXj; cases hXj
          rw [hjj0]
        -- Among {A, B, C}, at least one lies outside G.chain ∪ Wlist!
        have hex_ext : ∃ U ∈ F, U ∉ G.chain ∧ U ∉ Wlist := by
          by_cases hA_ok : A ∉ G.chain ∧ A ∉ Wlist
          · exact ⟨A, hAF, hA_ok.1, hA_ok.2⟩
          · by_cases hB_ok : B ∉ G.chain ∧ B ∉ Wlist
            · exact ⟨B, hBF, hB_ok.1, hB_ok.2⟩
            · by_cases hC_ok : C ∉ G.chain ∧ C ∉ Wlist
              · exact ⟨C, hCF, hC_ok.1, hC_ok.2⟩
              · exfalso
                -- Each of A, B, C is in G.chain or in Wlist; since at most 1 is in G.chain (chain)
                -- and at most 1 is in Wlist (all equal Wfn j0), impossible!
                have hA_or : A ∈ G.chain ∨ A = Wfn j0 := by
                  by_cases h1 : A ∈ G.chain; exact Or.inl h1
                  exact Or.inr (hnot_other_W A hv.1 (by by_cases h2 : A ∈ Wlist; exact h2; exact False.elim (hA_ok ⟨h1, h2⟩)))
                have hB_or : B ∈ G.chain ∨ B = Wfn j0 := by
                  by_cases h1 : B ∈ G.chain; exact Or.inl h1
                  exact Or.inr (hnot_other_W B hv.2.1 (by by_cases h2 : B ∈ Wlist; exact h2; exact False.elim (hB_ok ⟨h1, h2⟩)))
                have hC_or : C ∈ G.chain ∨ C = Wfn j0 := by
                  by_cases h1 : C ∈ G.chain; exact Or.inl h1
                  exact Or.inr (hnot_other_W C hv.2.2.1 (by by_cases h2 : C ∈ Wlist; exact h2; exact False.elim (hC_ok ⟨h1, h2⟩)))
                rcases hA_or with hA1 | hA2 <;> rcases hB_or with hB1 | hB2 <;> rcases hC_or with hC1 | hC2
                · exact hnc A hA1 B hB1 hv.2.2.2.1
                · exact hnc A hA1 B hB1 hv.2.2.2.1
                · exact hnc A hA1 C hC1 hv.2.2.2.2.1
                · exact inc_ne hv.2.2.2.2.2 (hB2.trans hC2.symm)
                · exact hnc B hB1 C hC1 hv.2.2.2.2.2
                · exact inc_ne hv.2.2.2.2.1 (hA2.trans hC2.symm)
                · exact inc_ne hv.2.2.2.1 (hA2.trans hB2.symm)
                · exact inc_ne hv.2.2.2.1 (hA2.trans hB2.symm)
        obtain ⟨U, hUF, hUC, hUW⟩ := hex_ext
        let all := U :: (G.chain ++ Wlist)
        have hall_nd : all.Nodup :=
          List.nodup_cons.mpr ⟨fun hm => (List.mem_append.mp hm).elim hUC hUW,
            nodup_append_disj G.hchain_nd hWlist_nd hchain_disj_W⟩
        have hall_sub : ∀ X ∈ all, X ∈ F := fun X hX => by
          cases List.mem_cons.mp hX with
          | inl e => exact e ▸ hUF
          | inr h1 => cases List.mem_append.mp h1 with
            | inl hc' => exact G.hchain_sub X hc'
            | inr hw => obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw; exact (hW_spec j hj).1
        have hle := length_le_of_subset_nodup hall_nd hall_sub
        have hWlist_len : Wlist.length = Slist.length := List.length_map ..
        simp only [all, List.length_cons, List.length_append, hWlist_len, hSlist_len] at hle
        omega

-- ============================================================================
-- Section 6: Headline theorems for V_3 and Lambda_3
-- ============================================================================

theorem sat_V3_n1 {F : List (SetN 1)} (hsat : V3Sat F) : 2 ≤ F.length := by
  have hf := full_mem_of_v3Sat hsat
  have he : sEmpty 1 ∈ F := by
    by_cases h : sEmpty 1 ∈ F
    · exact h
    · exfalso
      obtain ⟨a, _, b, _, c, _, hab, _, _⟩ := empty_not_mem_gives_a3 hsat h
      obtain ⟨i, hai, hbi⟩ := not_sub_exists hab.1
      obtain ⟨j, hbj, haj⟩ := not_sub_exists hab.2
      have hij : i = j := Fin.ext (by omega)
      rw [hij, haj] at hai; cases hai
  have hne : sEmpty 1 ≠ sFull 1 := empty_ne_full (by omega)
  have hnd : [sEmpty 1, sFull 1].Nodup :=
    List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h), nodup_singleton _⟩
  exact length_le_of_subset_nodup hnd (fun X hX => by
    rcases List.mem_cons.mp hX with rfl | h1
    · exact he
    · exact List.mem_singleton.mp h1 ▸ hf)

theorem sat_V3_ge_n_add_2 {n : Nat} {F : List (SetN n)} (hn : 2 ≤ n) (hsat : V3Sat F) :
    n + 2 ≤ F.length := by
  by_cases he : sEmpty n ∈ F
  · have h := empty_mem_v3Sat_ge_2n (by omega) hsat he; omega
  · exact no_empty_v3Sat_ge_n_add_2 hn hsat he

theorem sat_Lambda3_ge_n_add_2 {n : Nat} {F : List (SetN n)} (hn : 2 ≤ n) (hsat : Lambda3Sat F) :
    n + 2 ≤ F.length := by
  have h := sat_V3_ge_n_add_2 hn (v3Sat_of_lambda3Sat hsat)
  rwa [List.length_map] at h

end V3Exact

#print axioms V3Exact.isV3_gives_embedding
#print axioms V3Exact.isLambda3_gives_embedding
#print axioms V3Exact.twoChainsFam_v3_sat
#print axioms V3Exact.empty_mem_v3Sat_ge_2n
#print axioms V3Exact.no_empty_v3Sat_ge_n_add_2
#print axioms V3Exact.sat_V3_ge_n_add_2
#print axioms V3Exact.sat_V3_n1
#print axioms V3Exact.sat_Lambda3_ge_n_add_2

