import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1932_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

private lemma list_getD_append_lt {α : Type} (a b : List α) (i : Nat) (d : α)
    (h : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  simp only [List.getD, List.getElem?_append_left h]

private lemma list_getD_append_ge {α : Type} (a b : List α) (i : Nat) (d : α)
    (h : a.length ≤ i) : (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp only [List.getD, List.getElem?_append_right h]

private lemma wires_length_aux (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
    x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      simp only [List.length_append, List.length_singleton]
      omega

private lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  exact wires_length_aux C.gates x

private lemma wires_append_gate (gs : List Gate) (g : Gate) (x : List Bool) :
    ({ gates := gs ++ [g], output := 0 } : Circuit).wires x =
    ({ gates := gs, output := 0 } : Circuit).wires x ++
      [g.op.eval (g.inputs.map fun i => (({ gates := gs, output := 0 } : Circuit).wires x).getD i false)] := by
  simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]

private def unitVec (m : Nat) (l : Fin m) : List Bool :=
  List.ofFn (fun h : Fin m => decide (h = l))

private lemma unitVec_length (m : Nat) (l : Fin m) : (unitVec m l).length = m := by
  simp [unitVec]

private lemma unitVec_getD (m : Nat) (l : Fin m) (w : Nat) (hw : w < m) :
    (unitVec m l).getD w false = decide (w = l.val) := by
  simp only [unitVec, List.getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some, Fin.ext_iff]

private def Fits (n : Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

private def Makes (n : Nat) (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) : Prop :=
  ReadsBack (2 * n) C ∧
  (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
    (C.wires (unitVec (2 * n) l)).getD w false =
      decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))

private def Shallow (n : Nat) (C : Circuit) (h : Nat) : Prop :=
  ∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
    ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)

private def targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image (fun j : Fin n => ⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩)

private lemma targetLit_inj (n : Nat) (i : Fin n) :
    Function.Injective (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
  intro j1 j2 heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  apply Fin.ext
  by_cases h1 : j1 = i <;> by_cases h2 : j2 = i <;> simp only [h1, h2, ↓reduceIte] at hv <;> omega

private lemma card_targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) :
    (targetSupp n i S).card = S.card :=
  Finset.card_image_of_injective S (targetLit_inj n i)

private lemma fits_iff_or {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (i z : Fin n) (hne : i ≠ z) :
    (∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ↔
    ((i ∈ M false i ∧ i ∈ M true z) ∨ (z ∈ M false i ∧ z ∈ M true z)) := by
  constructor
  · rintro ⟨j, h1, h2, hiff⟩
    by_cases hji : j = i
    · left; subst hji; exact ⟨h1, h2⟩
    · have hjz : j = z := by
        by_contra hnz
        exact hji (hiff.mpr hnz)
      right; subst hjz; exact ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨i, h1, h2, by simp [hne]⟩
    · exact ⟨z, h1, h2, by simp [hne.symm]⟩

private structure Built (m H : Nat) where
  gates : List Gate
  lvl : Nat → Nat
  supp : Nat → Finset (Fin m)
  hRB : ReadsBack m { gates := gates, output := 0 }
  hOr2 : ∀ g ∈ gates, g.op = GateOp.or ∧ g.inputs.length = 2
  hLvl0 : ∀ w < m, lvl w = 0
  hSupp0 : ∀ w (hw : w < m), supp w = {⟨w, hw⟩}
  hLvlLe : ∀ j < gates.length, lvl (m + j) ≤ H
  hLvlG : ∀ j < gates.length, ∀ w ∈ (gateAt { gates := gates, output := 0 } j).inputs, lvl w < lvl (m + j)
  hEval : ∀ w < m + gates.length, ∀ l : Fin m,
    (({ gates := gates, output := 0 } : Circuit).wires (unitVec m l)).getD w false = decide (l ∈ supp w)

private def Built.init (m H : Nat) : Built m H where
  gates := []
  lvl := fun _ => 0
  supp := fun w => if hw : w < m then {⟨w, hw⟩} else ∅
  hRB := fun j hj => by simp at hj
  hOr2 := fun _ hg => by simp at hg
  hLvl0 := fun _ _ => rfl
  hSupp0 := fun w hw => by simp only [hw, ↓reduceDIte]
  hLvlLe := fun j hj => by simp at hj
  hLvlG := fun j hj => by simp at hj
  hEval := fun w hw l => by
    simp only [List.length_nil, Nat.add_zero] at hw
    simp only [Circuit.wires, List.foldl_nil, unitVec_getD m l w hw, hw, ↓reduceDIte,
      Finset.mem_singleton, Fin.ext_iff, eq_comm]

private def Built.pushOr {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) : Built m H where
  gates := B.gates ++ [⟨GateOp.or, [u, v]⟩]
  lvl := fun w => if w = m + B.gates.length then max (B.lvl u) (B.lvl v) + 1 else B.lvl w
  supp := fun w => if w = m + B.gates.length then B.supp u ∪ B.supp v else B.supp w
  hRB := by
    intro j hj w hw
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } j =
          gateAt { gates := B.gates, output := 0 } j := by
        simp only [gateAt, list_getD_append_lt B.gates _ j _ hlt]
      rw [hgt] at hw
      exact B.hRB j hlt w hw
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } B.gates.length =
          ⟨GateOp.or, [u, v]⟩ := by
        simp only [gateAt, list_getD_append_ge B.gates _ B.gates.length _ (le_refl _), Nat.sub_self]
        rfl
      rw [hgt] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
  hOr2 := by
    intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact B.hOr2 g h1
    · exact ⟨rfl, rfl⟩
  hLvl0 := by
    intro w hw
    have hne : w ≠ m + B.gates.length := by omega
    simp only [hne, ↓reduceIte]
    exact B.hLvl0 w hw
  hSupp0 := by
    intro w hw
    have hne : w ≠ m + B.gates.length := by omega
    simp only [hne, ↓reduceIte]
    exact B.hSupp0 w hw
  hLvlLe := by
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hne : m + j ≠ m + B.gates.length := by omega
      simp only [hne, ↓reduceIte]
      exact B.hLvlLe j hlt
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      simp only [↓reduceIte]
      omega
  hLvlG := by
    intro j hj w hw
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } j =
          gateAt { gates := B.gates, output := 0 } j := by
        simp only [gateAt, list_getD_append_lt B.gates _ j _ hlt]
      rw [hgt] at hw
      have hwm : w < m + j := B.hRB j hlt w hw
      have hne1 : w ≠ m + B.gates.length := by omega
      have hne2 : m + j ≠ m + B.gates.length := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact B.hLvlG j hlt w hw
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } B.gates.length =
          ⟨GateOp.or, [u, v]⟩ := by
        simp only [gateAt, list_getD_append_ge B.gates _ B.gates.length _ (le_refl _), Nat.sub_self]
        rfl
      rw [hgt] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw' | hw'
      · rw [hw']
        have hne : u ≠ m + B.gates.length := by omega
        simp only [hne, ↓reduceIte]
        exact Nat.lt_succ_of_le (le_max_left _ _)
      · rw [hw']
        have hne : v ≠ m + B.gates.length := by omega
        simp only [hne, ↓reduceIte]
        exact Nat.lt_succ_of_le (le_max_right _ _)
  hEval := by
    intro w hw l
    rw [List.length_append, List.length_singleton] at hw
    rw [wires_append_gate]
    have hlen : (({ gates := B.gates, output := 0 } : Circuit).wires (unitVec m l)).length =
        m + B.gates.length := by
      rw [wires_length, unitVec_length, Circuit.size]
    by_cases hlt : w < m + B.gates.length
    · have hne : w ≠ m + B.gates.length := by omega
      rw [list_getD_append_lt _ _ w false (by omega)]
      simp only [hne, ↓reduceIte]
      exact B.hEval w hlt l
    · have hweq : w = m + B.gates.length := by omega
      subst hweq
      rw [list_getD_append_ge _ _ (m + B.gates.length) false (by omega), hlen, Nat.sub_self]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      rw [B.hEval u hu l, B.hEval v hv l]
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, Finset.mem_union]
      by_cases h1 : l ∈ B.supp u <;> by_cases h2 : l ∈ B.supp v <;> simp [h1, h2]

private def Extends {m H : Nat} (B1 B2 : Built m H) : Prop :=
  B1.gates.length ≤ B2.gates.length ∧
  ∀ w < m + B1.gates.length, B2.lvl w = B1.lvl w ∧ B2.supp w = B1.supp w

private lemma Extends.refl {m H : Nat} (B : Built m H) : Extends B B :=
  ⟨le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma Extends.trans {m H : Nat} {B1 B2 B3 : Built m H}
    (h12 : Extends B1 B2) (h23 : Extends B2 B3) : Extends B1 B3 :=
  ⟨le_trans h12.1 h23.1, fun w hw => by
    have h1 := h12.2 w hw
    have hle := h12.1
    have h2 := h23.2 w (by omega)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

private lemma Extends.pushOr {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    Extends B (B.pushOr u v hu hv hlu hlv) := by
  refine ⟨by simp [Built.pushOr], fun w hw => ?_⟩
  have hne : w ≠ m + B.gates.length := by omega
  simp [Built.pushOr, hne]

private lemma pushOr_len {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).gates.length = B.gates.length + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_lvl {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).lvl (m + B.gates.length) = max (B.lvl u) (B.lvl v) + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_supp {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).supp (m + B.gates.length) = B.supp u ∪ B.supp v := by
  simp [Built.pushOr]

private lemma pushOrArray {m H : Nat} (N : Nat) (B : Built m H)
    (u v : Fin N → Nat)
    (hu : ∀ q, u q < m + B.gates.length ∧ B.lvl (u q) < H)
    (hv : ∀ q, v q < m + B.gates.length ∧ B.lvl (v q) < H) :
    ∃ (B' : Built m H) (out : Fin N → Nat),
      Extends B B' ∧
      B'.gates.length = B.gates.length + N ∧
      ∀ q, out q < m + B'.gates.length ∧
        B'.lvl (out q) = max (B.lvl (u q)) (B.lvl (v q)) + 1 ∧
        B'.supp (out q) = B.supp (u q) ∪ B.supp (v q) := by
  induction N generalizing B with
  | zero =>
      exact ⟨B, fun q => Fin.elim0 q, Extends.refl B, by omega, fun q => Fin.elim0 q⟩
  | succ N ih =>
      rcases ih B (fun q => u q.castSucc) (fun q => v q.castSucc)
        (fun q => hu q.castSucc) (fun q => hv q.castSucc) with ⟨B1, out1, hE1, hLen1, hSp1⟩
      let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      have huL : u last < m + B1.gates.length := by have := (hu last).1; omega
      have hvL : v last < m + B1.gates.length := by have := (hv last).1; omega
      have hlu_eq : B1.lvl (u last) = B.lvl (u last) := (hE1.2 _ (hu last).1).1
      have hlv_eq : B1.lvl (v last) = B.lvl (v last) := (hE1.2 _ (hv last).1).1
      have hsu_eq : B1.supp (u last) = B.supp (u last) := (hE1.2 _ (hu last).1).2
      have hsv_eq : B1.supp (v last) = B.supp (v last) := (hE1.2 _ (hv last).1).2
      let B2 := B1.pushOr (u last) (v last) huL hvL (by rw [hlu_eq]; exact (hu last).2) (by rw [hlv_eq]; exact (hv last).2)
      have hE2 : Extends B1 B2 := Extends.pushOr B1 _ _ _ _ _ _
      have hLen2 : B2.gates.length = B1.gates.length + 1 := pushOr_len B1 _ _ _ _ _ _
      let out2 : Fin (N + 1) → Nat := fun q =>
        if hq : q.val < N then out1 ⟨q.val, hq⟩ else m + B1.gates.length
      refine ⟨B2, out2, hE1.trans hE2, by omega, fun q => ?_⟩
      by_cases hq : q.val < N
      · simp only [out2, hq, ↓reduceDIte]
        have h1 := hSp1 ⟨q.val, hq⟩
        have hqeq : (⟨q.val, hq⟩ : Fin N).castSucc = q := Fin.ext rfl
        rw [hqeq] at h1
        refine ⟨by omega, ?_, ?_⟩
        · rw [(hE2.2 _ h1.1).1]; exact h1.2.1
        · rw [(hE2.2 _ h1.1).2]; exact h1.2.2
      · simp only [out2, hq, ↓reduceDIte]
        have hqeq : q = last := Fin.ext (by have := q.isLt; dsimp [last]; omega)
        subst hqeq
        refine ⟨by omega, ?_, ?_⟩
        · dsimp [B2]; rw [pushOr_new_lvl, hlu_eq, hlv_eq]
        · dsimp [B2]; rw [pushOr_new_supp, hsu_eq, hsv_eq]

private lemma buildTree (m H : Nat) : ∀ (k : Nat), k ≤ H → ∀ (B : Built m H) (L : List (Fin m)),
    1 ≤ L.length → L.length ≤ 2 ^ k →
    ∃ (B' : Built m H) (w : Nat), Extends B B' ∧ w < m + B'.gates.length ∧
      B'.lvl w ≤ k ∧ B'.supp w = L.toFinset := by
  intro k
  induction k with
  | zero =>
      intro _ B L hne hle
      have hlen1 : L.length = 1 := by simp only [Nat.pow_zero] at hle; omega
      cases L with
      | nil => simp at hne
      | cons a t =>
          cases t with
          | nil =>
              refine ⟨B, a.val, Extends.refl B, by have := a.isLt; omega, ?_, ?_⟩
              · rw [B.hLvl0 a.val a.isLt]
              · rw [B.hSupp0 a.val a.isLt]; simp
          | cons _ _ => simp at hlen1
  | succ k ih =>
      intro hkH B L hne hle
      by_cases hle' : L.length ≤ 2 ^ k
      · rcases ih (by omega) B L hne hle' with ⟨B', w, hE, hw, hlvl, hsupp⟩
        exact ⟨B', w, hE, hw, by omega, hsupp⟩
      · have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        let L1 := L.take (2 ^ k)
        let L2 := L.drop (2 ^ k)
        have hL1_len : L1.length = 2 ^ k := List.length_take_of_le (by omega)
        have hL2_len : L2.length = L.length - 2 ^ k := List.length_drop
        rcases ih (by omega) B L1 (by omega) (by omega) with ⟨B1, w1, hE1, hw1, hlvl1, hsupp1⟩
        rcases ih (by omega) B1 L2 (by omega) (by omega) with ⟨B2, w2, hE2, hw2, hlvl2, hsupp2⟩
        have hw1' : w1 < m + B2.gates.length := by have := hE2.1; omega
        have hlvl1' : B2.lvl w1 < H := by rw [(hE2.2 w1 hw1).1]; omega
        have hlvl2' : B2.lvl w2 < H := by omega
        let B3 := B2.pushOr w1 w2 hw1' hw2 hlvl1' hlvl2'
        have hE3 : Extends B2 B3 := Extends.pushOr B2 w1 w2 hw1' hw2 hlvl1' hlvl2'
        refine ⟨B3, m + B2.gates.length, (hE1.trans hE2).trans hE3, ?_, ?_, ?_⟩
        · dsimp [B3]; rw [pushOr_len]; omega
        · dsimp [B3]; rw [pushOr_new_lvl, (hE2.2 w1 hw1).1]; omega
        · dsimp [B3]; rw [pushOr_new_supp, (hE2.2 w1 hw1).2, hsupp1, hsupp2]
          ext x
          simp only [Finset.mem_union, List.mem_toFinset, ← List.mem_append, L1, L2,
            List.take_append_drop]

private lemma buildAllTrees {n h : Nat} (A : Fin n → Finset (Fin n))
    (hA : ∀ i : Fin n, 1 ≤ (A i).card ∧ (A i).card ≤ 2 ^ h) :
    ∀ t : Nat, t ≤ n →
      ∃ (B : Built (2 * n) h) (W : ∀ i : Fin n, i.val < t → Nat),
        ∀ i (hi : i.val < t),
          W i hi < 2 * n + B.gates.length ∧
          B.supp (W i hi) = targetSupp n i (A i) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact ⟨Built.init (2 * n) h, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
        fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨B1, W1, hW1⟩
      let i0 : Fin n := ⟨t, by omega⟩
      let S0 := targetSupp n i0 (A i0)
      have hcard : S0.card = (A i0).card := card_targetSupp n i0 (A i0)
      have hlen : S0.toList.length = (A i0).card := by rw [Finset.length_toList, hcard]
      rcases buildTree (2 * n) h h (le_refl h) B1 S0.toList (by have := (hA i0).1; omega)
          (by have := (hA i0).2; omega) with ⟨B2, w0, hE, hw0, _, hsupp0⟩
      let W2 : ∀ i : Fin n, i.val < t + 1 → Nat := fun i hi =>
        if hlt : i.val < t then W1 i hlt else w0
      refine ⟨B2, W2, fun i hi => ?_⟩
      by_cases hlt : i.val < t
      · simp only [W2, hlt, ↓reduceDIte]
        have h1 := hW1 i hlt
        refine ⟨by have := hE.1; omega, ?_⟩
        rw [(hE.2 _ h1.1).2]; exact h1.2
      · simp only [W2, hlt, ↓reduceDIte]
        have hieq : i = i0 := Fin.ext (by dsimp [i0]; omega)
        subst hieq
        refine ⟨hw0, ?_⟩
        rw [hsupp0]
        ext x; simp [S0]

private lemma makes_shallow_of_card_le {n h : Nat} (A : Fin n → Finset (Fin n))
    (hA : ∀ i : Fin n, 1 ≤ (A i).card ∧ (A i).card ≤ 2 ^ h) :
    ∃ C : Circuit, Makes n (fun _ => A) C ∧ Shallow n C h := by
  rcases buildAllTrees A hA n (le_refl n) with ⟨B, W, hW⟩
  let C : Circuit := { gates := B.gates, output := 0 }
  refine ⟨C, ⟨B.hRB, B.hOr2, fun _ i => ?_⟩, ⟨B.lvl, B.hLvl0, fun j hj => ⟨B.hLvlLe j hj, B.hLvlG j hj⟩⟩⟩
  have hi := hW i i.isLt
  refine ⟨W i i.isLt, hi.1, fun l => ?_⟩
  rw [B.hEval (W i i.isLt) hi.1 l, hi.2]
  simp only [targetSupp, Finset.mem_image]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
  · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩

private lemma tournament_regular {n d : Nat} (hn : n = 2 * d + 1)
    (A : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ A i)
    (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : Fits n (fun _ => A)) :
    (∀ i : Fin n, ((A i).erase i).card = d) ∧
    (∀ i z : Fin n, i ≠ z → (z ∈ (A i).erase i ↔ i ∉ (A z).erase z)) ∧
    (∀ i : Fin n, (Finset.univ.filter (fun u : Fin n => i ∈ (A u).erase u)).card = d) := by
  let out : Fin n → Finset (Fin n) := fun i => (A i).erase i
  have hout_le : ∀ i : Fin n, (out i).card ≤ d := by
    intro i
    have h1 := Finset.card_erase_of_mem (hself i)
    have h2 := hcard i
    dsimp [out]; omega
  have hcover : ∀ i z : Fin n, i ≠ z → z ∈ out i ∨ i ∈ out z := by
    intro i z hne
    have hor := (fits_iff_or (fun _ => A) i z hne).mp (hfits i z hne)
    rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
    · right; exact Finset.mem_erase.mpr ⟨hne, h2⟩
    · left; exact Finset.mem_erase.mpr ⟨hne.symm, h1⟩
  have hpair_ge : ∀ i z : Fin n, i ≠ z →
      1 ≤ (if z ∈ out i then 1 else 0) + (if i ∈ out z then 1 else 0) := by
    intro i z hne
    rcases hcover i z hne with h1 | h2
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
  have hsum_ge : n * (n - 1) ≤ 2 * Finset.univ.sum (fun i : Fin n => (out i).card) := by
    have h1 : ∀ i : Fin n, n - 1 ≤ (out i).card + (Finset.univ.filter (fun z : Fin n => i ∈ out z)).card := by
      intro i
      have hcard_er : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [← hcard_er]
      have hsub : Finset.univ.erase i ⊆ out i ∪ Finset.univ.filter (fun z : Fin n => i ∈ out z) := by
        intro z hz
        have hne : i ≠ z := (Finset.mem_erase.mp hz).1.symm
        rw [Finset.mem_union]
        rcases hcover i z hne with hzi | hiz
        · left; exact hzi
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hiz⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hsum1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib] at hsum1
    have hdouble : Finset.univ.sum (fun i : Fin n => (Finset.univ.filter (fun z : Fin n => i ∈ out z)).card) =
        Finset.univ.sum (fun i : Fin n => (out i).card) := by
      have hrew1 : ∀ i : Fin n, (Finset.univ.filter (fun z : Fin n => i ∈ out z)).card =
          Finset.univ.sum (fun z : Fin n => if i ∈ out z then 1 else 0) := by
        intro i; rw [Finset.card_filter]
      have hrew2 : ∀ z : Fin n, (out z).card =
          Finset.univ.sum (fun i : Fin n => if i ∈ out z then 1 else 0) := by
        intro z; rw [← Finset.card_filter]; congr 1; ext i; simp
      simp_rw [hrew1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun z _ => (hrew2 z).symm)
    rw [hdouble] at hsum1
    omega
  have hsum_le : Finset.univ.sum (fun i : Fin n => (out i).card) ≤ n * d := by
    calc Finset.univ.sum (fun i : Fin n => (out i).card)
        ≤ Finset.univ.sum (fun _ : Fin n => d) := Finset.sum_le_sum (fun i _ => hout_le i)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_eq : Finset.univ.sum (fun i : Fin n => (out i).card) = n * d := by
    have hsub : n - 1 = 2 * d := by omega
    have : n * (n - 1) = 2 * (n * d) := by rw [hsub]; ring
    omega
  have hout_eq : ∀ i : Fin n, (out i).card = d := by
    intro i
    by_contra hne
    have hlt : (out i).card < d := lt_of_le_of_ne (hout_le i) hne
    have hlt_sum : Finset.univ.sum (fun j : Fin n => (out j).card) < Finset.univ.sum (fun _ : Fin n => d) :=
      Finset.sum_lt_sum (fun j _ => hout_le j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    omega
  have hno_both : ∀ i z : Fin n, i ≠ z → ¬ (z ∈ out i ∧ i ∈ out z) := by
    intro i z hne hboth
    have h2 : 2 ≤ (if z ∈ out i then 1 else 0) + (if i ∈ out z then 1 else 0) := by
      simp [hboth.1, hboth.2]
    have hsum_pairs : ∀ u : Fin n,
        Finset.univ.sum (fun v : Fin n => if v ∈ out u then 1 else 0) = (out u).card := by
      intro u; rw [← Finset.card_filter]; congr 1; ext v; simp
    have htot : Finset.univ.sum (fun u : Fin n => (Finset.univ.erase u).sum (fun v =>
        (if v ∈ out u then 1 else 0) + (if u ∈ out v then 1 else 0))) =
        2 * Finset.univ.sum (fun u : Fin n => (out u).card) := by
      have hdiag : ∀ u : Fin n, (Finset.univ.erase u).sum (fun v =>
          (if v ∈ out u then 1 else 0) + (if u ∈ out v then 1 else 0)) =
          Finset.univ.sum (fun v => (if v ∈ out u then 1 else 0) + (if u ∈ out v then 1 else 0)) := by
        intro u
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        have huu : u ∉ out u := fun h => (Finset.mem_erase.mp h).1 rfl
        simp [huu]
      simp_rw [hdiag, Finset.sum_add_distrib]
      have hcomm : Finset.univ.sum (fun u : Fin n => Finset.univ.sum (fun v : Fin n => if u ∈ out v then 1 else 0)) =
          Finset.univ.sum (fun v : Fin n => Finset.univ.sum (fun u : Fin n => if u ∈ out v then 1 else 0)) :=
        Finset.sum_comm
      rw [hcomm]
      simp_rw [hsum_pairs]
      omega
    have hstrict : Finset.univ.sum (fun u : Fin n => (Finset.univ.erase u).sum (fun _ => (1 : Nat))) <
        Finset.univ.sum (fun u : Fin n => (Finset.univ.erase u).sum (fun v =>
          (if v ∈ out u then 1 else 0) + (if u ∈ out v then 1 else 0))) := by
      refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum (fun v hv => hpair_ge u v (Finset.mem_erase.mp hv).1.symm)) ?_
      refine ⟨i, Finset.mem_univ i, ?_⟩
      refine Finset.sum_lt_sum (fun v hv => hpair_ge i v (Finset.mem_erase.mp hv).1.symm) ?_
      exact ⟨z, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ z⟩, by omega⟩
    have hlhs : Finset.univ.sum (fun u : Fin n => (Finset.univ.erase u).sum (fun _ => (1 : Nat))) = n * (n - 1) := by
      have h1 : ∀ u : Fin n, (Finset.univ.erase u).sum (fun _ => (1 : Nat)) = n - 1 := by
        intro u
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hlhs, htot, hsum_eq] at hstrict
    have hsub : n - 1 = 2 * d := by omega
    have : n * (n - 1) = 2 * (n * d) := by rw [hsub]; ring
    omega
  have hiff : ∀ i z : Fin n, i ≠ z → (z ∈ out i ↔ i ∉ out z) := by
    intro i z hne
    constructor
    · intro hzi hiz; exact hno_both i z hne ⟨hzi, hiz⟩
    · intro hniz
      rcases hcover i z hne with hzi | hiz
      · exact hzi
      · exact False.elim (hniz hiz)
  have hindeg : ∀ i : Fin n, (Finset.univ.filter (fun u : Fin n => i ∈ out u)).card = d := by
    intro i
    have heq : Finset.univ.filter (fun u : Fin n => i ∈ out u) = Finset.univ.erase i \ out i := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hui : u = i
      · subst hui
        have hni : u ∉ out u := fun h => (Finset.mem_erase.mp h).1 rfl
        simp [hni]
      · have h1 := hiff i u (Ne.symm hui)
        tauto
    rw [heq]
    have hsub : out i ⊆ Finset.univ.erase i := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ u⟩
    have hsp := Finset.card_sdiff_add_card_eq_card hsub
    have hce : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hoi := hout_eq i
    omega
  exact ⟨hout_eq, hiff, hindeg⟩

private lemma transGen_to_list {α : Type} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) :
    ∃ (L : List α) (h1 : 1 ≤ L.length), L[0]'(by omega) = a ∧
      (∀ k (hk : k + 1 < L.length), R (L[k]'(by omega)) (L[k + 1]'hk)) ∧
      R (L[L.length - 1]'(by omega)) b := by
  induction h with
  | single hab =>
      refine ⟨[a], by simp, rfl, fun k hk => by simp at hk, ?_⟩
      simpa using hab
  | @tail c _ _ hbc ih =>
      rcases ih with ⟨L, hlen, h0, hstep, hlast⟩
      refine ⟨L ++ [c], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]; exact h0
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hstep k hlt
        · have hkeq : k = L.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hsub : k + 1 - L.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          have hke : L[k]'(by omega) = L[L.length - 1]'(by omega) := by congr 1
          rw [hke]
          exact hlast
      · rw [List.getElem_append_right (by simp)]
        have hsub : (L ++ [c]).length - 1 - L.length = 0 := by simp
        simp only [hsub, List.getElem_cons_zero]
        exact hbc

private lemma exists_min_cycle {α : Type} {R : α → α → Prop}
    (hirref : ∀ x, ¬ R x x)
    (hcyc : ∃ u, Relation.TransGen R u u) :
    ∃ L : List α, 2 ≤ L.length ∧ L.Nodup ∧
      ∀ k (hk : k < L.length), R (L[k]'hk) (L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  classical
  let P : Nat → Prop := fun m => 2 ≤ m ∧ ∃ L : List α, L.length = m ∧
    ∀ k (hk : k < L.length), R (L[k]'hk) (L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)))
  have hexP : ∃ m, P m := by
    rcases hcyc with ⟨u, hu⟩
    rcases transGen_to_list hu with ⟨L, hlen, h0, hstep, hlast⟩
    have hge2 : 2 ≤ L.length := by
      by_contra hlt
      have hlen1 : L.length = 1 := by omega
      have : L[0]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
      rw [h0] at this
      rw [← this] at hlast
      exact hirref u hlast
    refine ⟨L.length, hge2, L, rfl, fun k hk => ?_⟩
    by_cases hlt : k + 1 < L.length
    · have hmod : (k + 1) % L.length = k + 1 := Nat.mod_eq_of_lt hlt
      have heq : L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[k + 1]'hlt := by congr 1
      rw [heq]; exact hstep k hlt
    · have hkeq : k = L.length - 1 := by omega
      have hmod : (k + 1) % L.length = 0 := by
        have : k + 1 = L.length := by omega
        rw [this, Nat.mod_self]
      have heq1 : L[k]'hk = L[L.length - 1]'(by omega) := by congr 1
      have heq2 : L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
      rw [heq1, heq2, h0]
      exact hlast
  let m := Nat.find hexP
  have hm : P m := Nat.find_spec hexP
  rcases hm with ⟨hm2, L, hLlen, hLstep⟩
  refine ⟨L, by omega, ?_, hLstep⟩
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  by_contra hne
  have hlt_or : i < j ∨ j < i := by
    have : i ≠ j := fun h => hne (Fin.ext h)
    omega
  have hcontra : ∀ (a b : Nat) (hab : a < b) (hb : b < L.length), L[a]'(by omega) = L[b]'hb → False := by
    intro a b hab hb heq
    have hge2 : 2 ≤ b - a := by
      by_contra h1
      have hba : b = a + 1 := by omega
      have hs := hLstep a (by omega)
      have hmod : (a + 1) % L.length = b := by rw [← hba, Nat.mod_eq_of_lt (by omega)]
      have he : L[(a + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[b]'(by omega) := by congr 1
      rw [he, ← heq] at hs
      exact hirref _ hs
    let L' := (L.drop a).take (b - a)
    have hL'len : L'.length = b - a := by
      dsimp [L']; rw [List.length_take, List.length_drop]; omega
    have hL'get : ∀ k (hk : k < L'.length), L'[k]'hk = L[a + k]'(by omega) := by
      intro k hk
      dsimp [L']
      rw [List.getElem_take, List.getElem_drop]
    have hP' : P (b - a) := by
      refine ⟨hge2, L', hL'len, fun k hk => ?_⟩
      rw [hL'get k hk]
      by_cases hlt : k + 1 < L'.length
      · have hmod : (k + 1) % L'.length = k + 1 := Nat.mod_eq_of_lt hlt
        have he1 : L'[(k + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = L'[k + 1]'hlt := by congr 1
        rw [he1, hL'get (k + 1) hlt]
        have hs := hLstep (a + k) (by omega)
        have hmod2 : (a + k + 1) % L.length = a + (k + 1) := Nat.mod_eq_of_lt (by omega)
        have he2 : L[(a + k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[a + (k + 1)]'(by omega) := by congr 1
        rwa [he2] at hs
      · have hkeq : k + 1 = L'.length := by omega
        have hmod : (k + 1) % L'.length = 0 := by rw [hkeq, Nat.mod_self]
        have he1 : L'[(k + 1) % L'.length]'(Nat.mod_lt _ (by omega)) = L'[0]'(by omega) := by congr 1
        rw [he1, hL'get 0 (by omega)]
        have hs := hLstep (a + k) (by omega)
        have hmod2 : (a + k + 1) % L.length = b := by
          have : a + k + 1 = b := by omega
          rw [this, Nat.mod_eq_of_lt hb]
        have he2 : L[(a + k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[b]'hb := by congr 1
        rw [he2, ← heq] at hs
        have h0eq : L[a + 0]'(by omega) = L[a]'(by omega) := by congr 1
        rw [h0eq]
        exact hs
    exact Nat.find_min hexP (show b - a < m by omega) hP'
  rcases hlt_or with hlt | hlt
  · exact hcontra i j hlt hj hij
  · exact hcontra j i hlt hi hij.symm

private lemma free_acyclic {n d h : Nat} (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    (P A : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ A i)
    (hPsub : ∀ i, P i ⊆ A i)
    (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : Fits n (fun _ => A))
    (huniq : ∀ B : Fin n → Finset (Fin n),
      (∀ i, i ∈ B i ∧ P i ⊆ B i ∧ (B i).card ≤ d + 1) →
      Fits n (fun _ => B) →
      (∃ C, Makes n (fun _ => B) C ∧ Shallow n C h) → B = A) :
    ∀ u : Fin n, ¬ Relation.TransGen (fun x y => y ∈ A x ∧ x ≠ y ∧ y ∉ P x) u u := by
  classical
  rcases tournament_regular hn A hself hcard hfits with ⟨hout_eq, hiff, _⟩
  let freeEdge : Fin n → Fin n → Prop := fun x y => y ∈ A x ∧ x ≠ y ∧ y ∉ P x
  intro u0 hu0
  have hirref : ∀ x, ¬ freeEdge x x := fun x hx => hx.2.1 rfl
  rcases exists_min_cycle hirref ⟨u0, hu0⟩ with ⟨L, hL2, hLnodup, hLstep⟩
  have hL3 : 3 ≤ L.length := by
    by_contra hlt
    have hlen2 : L.length = 2 := by omega
    have h01 := hLstep 0 (by omega)
    have h10 := hLstep 1 (by omega)
    have hmod0 : (0 + 1) % L.length = 1 := by rw [hlen2]
    have hmod1 : (1 + 1) % L.length = 0 := by rw [hlen2]
    have he0 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by congr 1
    have he1 : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
    rw [he0] at h01
    rw [he1] at h10
    have hne : L[0]'(by omega) ≠ L[1]'(by omega) := h01.2.1
    have h1m : L[1]'(by omega) ∈ (A (L[0]'(by omega))).erase (L[0]'(by omega)) :=
      Finset.mem_erase.mpr ⟨hne.symm, h01.1⟩
    have h0m : L[0]'(by omega) ∈ (A (L[1]'(by omega))).erase (L[1]'(by omega)) :=
      Finset.mem_erase.mpr ⟨hne, h10.1⟩
    exact (hiff _ _ hne).mp h1m h0m
  let nxt : Fin n → Fin n := fun v =>
    if hv : v ∈ L then L[(L.idxOf v + 1) % L.length]'(Nat.mod_lt _ (by omega)) else v
  let prv : Fin n → Fin n := fun v =>
    if hv : v ∈ L then L[(L.idxOf v + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) else v
  have hidx_lt : ∀ v, v ∈ L → L.idxOf v < L.length := fun v hv => List.idxOf_lt_length_of_mem hv
  have hget_idx : ∀ v (hv : v ∈ L), L[L.idxOf v]'(hidx_lt v hv) = v := fun v hv =>
    List.getElem_idxOf (hidx_lt v hv)
  have hidx_get : ∀ k (hk : k < L.length), L.idxOf (L[k]'hk) = k := fun k hk =>
    List.Nodup.idxOf_getElem hLnodup k hk
  have hnxt_mem : ∀ v, v ∈ L → nxt v ∈ L := by
    intro v hv
    simp only [nxt, hv, ↓reduceDIte]
    exact List.getElem_mem _
  have hprv_nxt : ∀ v, v ∈ L → prv (nxt v) = v := by
    intro v hv
    have hnm := hnxt_mem v hv
    simp only [prv, hnm, ↓reduceDIte]
    have hnx : nxt v = L[(L.idxOf v + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
      simp only [nxt, hv, ↓reduceDIte]
    have hidx : L.idxOf (nxt v) = (L.idxOf v + 1) % L.length := by
      rw [hnx]; exact hidx_get _ _
    have hmod : (L.idxOf (nxt v) + L.length - 1) % L.length = L.idxOf v := by
      rw [hidx]
      have hlt := hidx_lt v hv
      by_cases hlast : L.idxOf v + 1 < L.length
      · rw [Nat.mod_eq_of_lt hlast]
        have : L.idxOf v + 1 + L.length - 1 = L.idxOf v + L.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      · have heq : L.idxOf v + 1 = L.length := by omega
        rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    have hge : L[(L.idxOf (nxt v) + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) =
        L[L.idxOf v]'(hidx_lt v hv) := by congr 1
    rw [hge, hget_idx v hv]
  have hnxt_edge : ∀ v, v ∈ L → freeEdge v (nxt v) := by
    intro v hv
    simp only [nxt, hv, ↓reduceDIte]
    have hs := hLstep (L.idxOf v) (hidx_lt v hv)
    rwa [hget_idx v hv] at hs
  let B : Fin n → Finset (Fin n) := fun v =>
    if v ∈ L then insert (prv v) ((A v).erase (nxt v)) else A v
  have hB_props : ∀ v, v ∈ B v ∧ P v ⊆ B v ∧ (B v).card ≤ d + 1 := by
    intro v
    by_cases hv : v ∈ L
    · simp only [B, hv, ↓reduceIte]
      have hedge := hnxt_edge v hv
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hedge.2.1, hself v⟩)
      · intro x hx
        apply Finset.mem_insert_of_mem
        refine Finset.mem_erase.mpr ⟨?_, hPsub v hx⟩
        intro heq; subst heq; exact hedge.2.2 hx
      · have h1 := Finset.card_insert_le (prv v) ((A v).erase (nxt v))
        have h2 := Finset.card_erase_of_mem hedge.1
        have h3 := hcard v
        have hpos : 1 ≤ (A v).card := Finset.card_pos.mpr ⟨v, hself v⟩
        omega
    · simp only [B, hv, ↓reduceIte]
      exact ⟨hself v, hPsub v, hcard v⟩
  have hB_fits : Fits n (fun _ => B) := by
    intro i z hne
    rw [fits_iff_or (fun _ => B) i z hne]
    have hor := (fits_iff_or (fun _ => A) i z hne).mp (hfits i z hne)
    rcases hor with ⟨_, hiz⟩ | ⟨hzi, _⟩
    · by_cases hz : z ∈ L
      · by_cases hi_nxt : i = nxt z
        · right
          have hiL : i ∈ L := by rw [hi_nxt]; exact hnxt_mem z hz
          have hpi : prv i = z := by rw [hi_nxt]; exact hprv_nxt z hz
          refine ⟨?_, (hB_props z).1⟩
          simp only [B, hiL, ↓reduceIte]
          rw [← hpi]
          exact Finset.mem_insert_self _ _
        · left
          refine ⟨(hB_props i).1, ?_⟩
          simp only [B, hz, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hi_nxt, hiz⟩)
      · left
        refine ⟨(hB_props i).1, ?_⟩
        simp only [B, hz, ↓reduceIte]; exact hiz
    · by_cases hi : i ∈ L
      · by_cases hz_nxt : z = nxt i
        · left
          have hzL : z ∈ L := by rw [hz_nxt]; exact hnxt_mem i hi
          have hpz : prv z = i := by rw [hz_nxt]; exact hprv_nxt i hi
          refine ⟨(hB_props i).1, ?_⟩
          simp only [B, hzL, ↓reduceIte]
          rw [← hpz]
          exact Finset.mem_insert_self _ _
        · right
          refine ⟨?_, (hB_props z).1⟩
          simp only [B, hi, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz_nxt, hzi⟩)
      · right
        refine ⟨?_, (hB_props z).1⟩
        simp only [B, hi, ↓reduceIte]; exact hzi
  have hB_circ : ∃ C, Makes n (fun _ => B) C ∧ Shallow n C h := by
    apply makes_shallow_of_card_le B
    intro v
    exact ⟨Finset.card_pos.mpr ⟨v, (hB_props v).1⟩, le_trans (hB_props v).2.2 hdh⟩
  have hBeq : B = A := huniq B hB_props hB_fits hB_circ
  let v0 := L[0]'(by omega)
  have hv0 : v0 ∈ L := List.getElem_mem _
  have hneq_np : nxt v0 ≠ prv v0 := by
    simp only [nxt, prv, hv0, ↓reduceDIte]
    have hi0 : L.idxOf v0 = 0 := hidx_get 0 (by omega)
    rw [hi0]
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp hLnodup)
      (a₁ := ⟨(0 + 1) % L.length, Nat.mod_lt _ (by omega)⟩)
      (a₂ := ⟨(0 + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩) heq
    have hv := congrArg Fin.val hinj
    dsimp only at hv
    rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hmemA : nxt v0 ∈ A v0 := (hnxt_edge v0 hv0).1
  have hnotB : nxt v0 ∉ B v0 := by
    simp only [B, hv0, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨hneq_np, fun h _ => h rfl⟩
  rw [hBeq] at hnotB
  exact hnotB hmemA

private lemma exists_source {α : Type} [DecidableEq α] (R : α → α → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen R x x)
    (S : Finset α) (hne : S.Nonempty) :
    ∃ s ∈ S, ∀ x ∈ S, ¬ R x s := by
  classical
  by_contra hno
  push Not at hno
  have hpred : ∀ x : S, ∃ y : S, R y.1 x.1 := by
    intro ⟨x, hx⟩
    rcases hno x hx with ⟨y, hy, hR⟩
    exact ⟨⟨y, hy⟩, hR⟩
  choose f hf using hpred
  rcases hne with ⟨x0, hx0⟩
  let g : Fin (S.card + 1) → S := fun k => f^[k.val] ⟨x0, hx0⟩
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, b, hgab, hab⟩
  have hwalk : ∀ m : Nat, ∀ y : S, 1 ≤ m → Relation.TransGen R (f^[m] y).1 y.1 := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
        intro y _
        cases m with
        | zero =>
            exact Relation.TransGen.single (hf y)
        | succ m =>
            have h1 := ih (f y) (by omega)
            rw [← Function.iterate_succ_apply] at h1
            exact Relation.TransGen.tail h1 (hf y)
  have hlt_or : a.val < b.val ∨ b.val < a.val := by
    have : a.val ≠ b.val := fun h => hab (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · have hadd : b.val = (b.val - a.val) + a.val := by omega
    have hw := hwalk (b.val - a.val) (f^[a.val] ⟨x0, hx0⟩) (by omega)
    rw [← Function.iterate_add_apply, ← hadd] at hw
    change Relation.TransGen R (g b).1 (g a).1 at hw
    rw [← hgab] at hw
    exact hacyc _ hw
  · have hadd : a.val = (a.val - b.val) + b.val := by omega
    have hw := hwalk (a.val - b.val) (f^[b.val] ⟨x0, hx0⟩) (by omega)
    rw [← Function.iterate_add_apply, ← hadd] at hw
    change Relation.TransGen R (g a).1 (g b).1 at hw
    rw [hgab] at hw
    exact hacyc _ hw

private lemma topo_list {α : Type} [DecidableEq α] (R : α → α → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen R x x) :
    ∀ k : Nat, ∀ S : Finset α, S.card = k →
      ∃ L : List α, L.length = k ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
        ∀ i j (hi : i < L.length) (hj : j < L.length), R (L[i]'hi) (L[j]'hj) → i < j := by
  intro k
  induction k with
  | zero =>
      intro S hcard
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨[], rfl, List.nodup_nil, fun x => by simp, fun i _ hi _ _ => by simp at hi⟩
  | succ k ih =>
      intro S hcard
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases exists_source R hacyc S hne with ⟨s, hsS, hsrc⟩
      have hcard' : (S.erase s).card = k := by
        rw [Finset.card_erase_of_mem hsS]; omega
      rcases ih (S.erase s) hcard' with ⟨L, hLlen, hLnodup, hLmem, hLord⟩
      have hsL : s ∉ L := by
        intro h
        have := (hLmem s).mp h
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨s :: L, by simp [hLlen], List.nodup_cons.mpr ⟨hsL, hLnodup⟩, ?_, ?_⟩
      · intro x
        simp only [List.mem_cons, hLmem, Finset.mem_erase]
        by_cases hxs : x = s
        · subst hxs; simp [hsS]
        · simp [hxs]
      · intro i j hi hj hR
        cases i with
        | zero =>
            cases j with
            | zero =>
                simp only [List.getElem_cons_zero] at hR
                exact False.elim (hsrc s hsS hR)
            | succ j => omega
        | succ i =>
            cases j with
            | zero =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
                have hmem : L[i]'(by simpa using hi) ∈ S :=
                  Finset.mem_of_mem_erase ((hLmem _).mp (List.getElem_mem _))
                exact False.elim (hsrc _ hmem hR)
            | succ j =>
                simp only [List.getElem_cons_succ] at hR
                have hlt := hLord i j (by simpa using hi) (by simpa using hj) hR
                omega

private lemma topo_rank {n : Nat} (R : Fin n → Fin n → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ rank : Fin n ≃ Fin n, ∀ u v : Fin n, R u v → (rank u).val < (rank v).val := by
  classical
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by rw [Finset.card_univ, Fintype.card_fin]
  rcases topo_list R hacyc n Finset.univ hcard with ⟨L, hLlen, hLnodup, hLmem, hLord⟩
  have hall : ∀ x : Fin n, x ∈ L := fun x => (hLmem x).mpr (Finset.mem_univ x)
  let rank : Fin n ≃ Fin n := {
    toFun := fun x => ⟨L.idxOf x, by have := List.idxOf_lt_length_of_mem (hall x); omega⟩
    invFun := fun k => L[k.val]'(by omega)
    left_inv := fun x => List.getElem_idxOf (List.idxOf_lt_length_of_mem (hall x))
    right_inv := fun k => Fin.ext (List.Nodup.idxOf_getElem hLnodup k.val (by omega))
  }
  refine ⟨rank, fun u v hR => ?_⟩
  have hu : L.idxOf u < L.length := List.idxOf_lt_length_of_mem (hall u)
  have hv : L.idxOf v < L.length := List.idxOf_lt_length_of_mem (hall v)
  have hgu : L[L.idxOf u]'hu = u := List.getElem_idxOf hu
  have hgv : L[L.idxOf v]'hv = v := List.getElem_idxOf hv
  have hR' : R (L[L.idxOf u]'hu) (L[L.idxOf v]'hv) := by rw [hgu, hgv]; exact hR
  exact hLord (L.idxOf u) (L.idxOf v) hu hv hR'

private lemma sum_Icc_one (d : Nat) :
    (Finset.Icc 1 d).sum id = (d + 1).choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hsub : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
      rw [hsub, Finset.sum_insert hnot, ih, id_eq]
      rw [show (d + 1 + 1).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 from Nat.choose_succ_succ (d + 1) 1,
        Nat.choose_one_right]

private lemma sum_range_two (m : Nat) :
    m + 2 * (Finset.range m).sum id = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, id_eq]
      nlinarith

private lemma sum_range_tri (m : Nat) :
    2 * (m + (Finset.range m).sum id) = m * (m + 1) := by
  have h := sum_range_two m
  nlinarith

private lemma sum_id_ge_range (S : Finset Nat) :
    (Finset.range S.card).sum id ≤ S.sum id := by
  induction hk : S.card generalizing S with
  | zero => simp
  | succ k ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let M := S.max' hne
      have hMS : M ∈ S := Finset.max'_mem S hne
      let S' := S.erase M
      have hS'card : S'.card = k := by
        dsimp [S']; rw [Finset.card_erase_of_mem hMS, hk]; omega
      have hS'sub : S' ⊆ Finset.range M := by
        intro x hx
        have hlt : x < M := lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx))
          (Finset.mem_erase.mp hx).1
        exact Finset.mem_range.mpr hlt
      have hkM : k ≤ M := by
        have hle := Finset.card_le_card hS'sub
        rw [hS'card, Finset.card_range] at hle
        exact hle
      have hih := ih S' hS'card
      rw [Finset.sum_range_succ, id_eq]
      have hsplit : M + S'.sum id = S.sum id := Finset.add_sum_erase S id hMS
      rw [← hsplit, Nat.add_comm M]
      exact Nat.add_le_add hih hkM

private lemma sum_div_two_pow (s K : Nat) :
    (Finset.range K).sum (fun a => s / 2 ^ a) ≤ 2 * s := by
  induction K generalizing s with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.pow_zero, Nat.div_one]
      have hrew : ∀ a : Nat, s / 2 ^ (a + 1) = (s / 2) / 2 ^ a := by
        intro a
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      simp_rw [hrew]
      have h1 := ih (s / 2)
      omega

private lemma sum_t_sq_le (W H : Nat) (t : Nat → Nat)
    (ht : ∀ j, 1 ≤ j → 2 ^ (j - 1) * t j * (t j + 1) ≤ W) :
    ((Finset.Ico 1 H).sum t) ^ 2 ≤ 16 * W := by
  let s1 := Nat.sqrt W
  let s2 := Nat.sqrt (W / 2)
  have hs1 : s1 ^ 2 ≤ W := by
    have := Nat.sqrt_le W
    nlinarith
  have hs2 : 2 * s2 ^ 2 ≤ W := by
    have h1 := Nat.sqrt_le (W / 2)
    have h2 : s2 ^ 2 ≤ W / 2 := by nlinarith
    omega
  have hodd : ∀ a : Nat, t (2 * a + 1) ≤ s1 / 2 ^ a := by
    intro a
    have h := ht (2 * a + 1) (by omega)
    have hpow : 2 ^ (2 * a + 1 - 1) = (2 ^ a) ^ 2 := by
      have : 2 * a + 1 - 1 = a + a := by omega
      rw [this, Nat.pow_add]; ring
    rw [hpow] at h
    have hsq : (2 ^ a * t (2 * a + 1)) ^ 2 ≤ W := by nlinarith
    have hle : 2 ^ a * t (2 * a + 1) ≤ s1 := Nat.le_sqrt.mpr (by nlinarith)
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr (by rw [Nat.mul_comm]; exact hle)
  have heven : ∀ a : Nat, t (2 * a + 2) ≤ s2 / 2 ^ a := by
    intro a
    have h := ht (2 * a + 2) (by omega)
    have hpow : 2 ^ (2 * a + 2 - 1) = 2 * (2 ^ a) ^ 2 := by
      have : 2 * a + 2 - 1 = (a + a) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.pow_add]; ring
    rw [hpow] at h
    have hsq : 2 * (2 ^ a * t (2 * a + 2)) ^ 2 ≤ W := by nlinarith
    have hsq2 : (2 ^ a * t (2 * a + 2)) ^ 2 ≤ W / 2 := by omega
    have hle : 2 ^ a * t (2 * a + 2) ≤ s2 := Nat.le_sqrt.mpr (by nlinarith)
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr (by rw [Nat.mul_comm]; exact hle)
  have hsum_le : (Finset.Ico 1 H).sum t ≤ 2 * s1 + 2 * s2 := by
    have hsub : Finset.Ico 1 H ⊆
        (Finset.range H).image (fun a => 2 * a + 1) ∪ (Finset.range H).image (fun a => 2 * a + 2) := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases hp : j % 2 = 1
      · left; exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
      · right; exact ⟨j / 2 - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hdisj : Disjoint ((Finset.range H).image (fun a => 2 * a + 1))
        ((Finset.range H).image (fun a => 2 * a + 2)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, heq⟩
      omega
    have h3 : ((Finset.range H).image (fun a => 2 * a + 1)).sum t =
        (Finset.range H).sum (fun a => t (2 * a + 1)) :=
      Finset.sum_image (fun a _ b _ h => by omega)
    have h4 : ((Finset.range H).image (fun a => 2 * a + 2)).sum t =
        (Finset.range H).sum (fun a => t (2 * a + 2)) :=
      Finset.sum_image (fun a _ b _ h => by omega)
    have h5 : (Finset.range H).sum (fun a => t (2 * a + 1)) ≤ 2 * s1 :=
      le_trans (Finset.sum_le_sum (fun a _ => hodd a)) (sum_div_two_pow s1 H)
    have h6 : (Finset.range H).sum (fun a => t (2 * a + 2)) ≤ 2 * s2 :=
      le_trans (Finset.sum_le_sum (fun a _ => heven a)) (sum_div_two_pow s2 H)
    calc (Finset.Ico 1 H).sum t
        ≤ ((Finset.range H).image (fun a => 2 * a + 1) ∪
            (Finset.range H).image (fun a => 2 * a + 2)).sum t := Finset.sum_le_sum_of_subset hsub
      _ = ((Finset.range H).image (fun a => 2 * a + 1)).sum t +
          ((Finset.range H).image (fun a => 2 * a + 2)).sum t := Finset.sum_union hdisj
      _ = (Finset.range H).sum (fun a => t (2 * a + 1)) +
          (Finset.range H).sum (fun a => t (2 * a + 2)) := by rw [h3, h4]
      _ ≤ 2 * s1 + 2 * s2 := Nat.add_le_add h5 h6
  have h12 : (2 * s1 + 2 * s2) ^ 2 ≤ 16 * W := by
    zify at hs1 hs2 ⊢
    nlinarith [sq_nonneg ((2 : ℤ) * s1 - 3 * s2)]
  exact le_trans (Nat.pow_le_pow_left hsum_le 2) h12

private lemma cauchy_nat {n : Nat} (g : Fin n → Nat) :
    (Finset.univ.sum g) ^ 2 ≤ n * Finset.univ.sum (fun i : Fin n => (g i) ^ 2) := by
  have h : ((Finset.univ.sum g : Nat) : ℤ) ^ 2 ≤
      ((n * Finset.univ.sum (fun i : Fin n => (g i) ^ 2) : Nat) : ℤ) := by
    push_cast
    have hnonneg : (0 : ℤ) ≤ Finset.univ.sum (fun i : Fin n =>
        Finset.univ.sum (fun j : Fin n => ((g i : ℤ) - (g j : ℤ)) ^ 2)) :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have hexpand : Finset.univ.sum (fun i : Fin n =>
        Finset.univ.sum (fun j : Fin n => ((g i : ℤ) - (g j : ℤ)) ^ 2)) =
        2 * (n : ℤ) * Finset.univ.sum (fun i : Fin n => (g i : ℤ) ^ 2) -
        2 * (Finset.univ.sum (fun i : Fin n => (g i : ℤ))) ^ 2 := by
      have hsq : ∀ i j : Fin n, ((g i : ℤ) - (g j : ℤ)) ^ 2 =
          (g i : ℤ) ^ 2 + (g j : ℤ) ^ 2 - 2 * (g i : ℤ) * (g j : ℤ) := fun i j => by ring
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun _ : Fin n => (g i : ℤ) ^ 2)) =
          (n : ℤ) * Finset.univ.sum (fun i : Fin n => (g i : ℤ) ^ 2) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      have h2 : Finset.univ.sum (fun _ : Fin n => Finset.univ.sum (fun j : Fin n => (g j : ℤ) ^ 2)) =
          (n : ℤ) * Finset.univ.sum (fun j : Fin n => (g j : ℤ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n => 2 * (g i : ℤ) * (g j : ℤ))) =
          2 * (Finset.univ.sum (fun i : Fin n => (g i : ℤ))) ^ 2 := by
        have h3a : ∀ i : Fin n, Finset.univ.sum (fun j : Fin n => 2 * (g i : ℤ) * (g j : ℤ)) =
            (2 * (g i : ℤ)) * Finset.univ.sum (fun j : Fin n => (g j : ℤ)) := by
          intro i; rw [Finset.mul_sum]
        simp_rw [h3a]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [h1, h2, h3]
      ring
    linarith
  exact_mod_cast h

private lemma distance_bounds {n d : Nat} (hn : n = 2 * d + 1)
    (P A : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ A i)
    (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : Fits n (fun _ => A))
    (rank : Fin n ≃ Fin n)
    (hfree : ∀ u v : Fin n, v ∈ A u → u ≠ v → v ∉ P u → (rank u).val < (rank v).val)
    (e : Nat)
    (hcost : Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) ≤ (d + 1).choose 2 + e) :
    let dist := fun i j : Fin n => ((rank j).val + n - (rank i).val) % n
    let missSet := fun i : Fin n => Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ A i)
    Finset.univ.sum (fun i : Fin n => (missSet i).card ^ 2) ≤ n * e ∧
    Finset.univ.sum (fun i : Fin n => (missSet i).sum (fun j => d + 1 - dist i j)) ≤ n * e := by
  classical
  rcases tournament_regular hn A hself hcard hfits with ⟨hout_eq, _, hindeg⟩
  let out : Fin n → Finset (Fin n) := fun i => (A i).erase i
  let dist : Fin n → Fin n → Nat := fun i j => ((rank j).val + n - (rank i).val) % n
  have hn_pos : 0 < n := by omega
  have hdist_z : ∀ i j : Fin n, i ≠ j →
      (dist i j : ℤ) = (rank j).val - (rank i).val +
        if (rank j).val < (rank i).val then (n : ℤ) else 0 := by
    intro i j hne
    have hrne : (rank i).val ≠ (rank j).val := fun h => hne (rank.injective (Fin.ext h))
    have hi := (rank i).isLt
    have hj := (rank j).isLt
    by_cases hlt : (rank j).val < (rank i).val
    · simp only [hlt, ↓reduceIte]
      have hmod : dist i j = (rank j).val + n - (rank i).val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      omega
    · simp only [hlt, ↓reduceIte, add_zero]
      have hmod : dist i j = (rank j).val - (rank i).val := by
        dsimp [dist]
        have heq : (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
  have hback_le : Finset.univ.sum (fun i : Fin n =>
      ((out i).filter (fun j => (rank j).val < (rank i).val)).card) ≤ (d + 1).choose 2 + e := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hcost
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, out, Finset.mem_erase] at hj ⊢
    refine ⟨hj.1.1, ?_⟩
    by_contra hnotP
    have hlt := hfree i j hj.1.2 hj.1.1.symm hnotP
    omega
  have htot_dist : Finset.univ.sum (fun i : Fin n => (out i).sum (fun j => dist i j)) ≤
      n * ((d + 1).choose 2 + e) := by
    have hz : ((Finset.univ.sum (fun i : Fin n => (out i).sum (fun j => dist i j)) : Nat) : ℤ) =
        (n : ℤ) * (Finset.univ.sum (fun i : Fin n =>
          ((out i).filter (fun j => (rank j).val < (rank i).val)).card) : Nat) := by
      push_cast
      have hrew : ∀ i : Fin n, (out i).sum (fun j => (dist i j : ℤ)) =
          (out i).sum (fun j => ((rank j).val : ℤ)) - (out i).sum (fun _ => ((rank i).val : ℤ)) +
          (n : ℤ) * (((out i).filter (fun j => (rank j).val < (rank i).val)).card : ℤ) := by
        intro i
        have hstep : (out i).sum (fun j => (dist i j : ℤ)) =
            (out i).sum (fun j => (((rank j).val : ℤ) - ((rank i).val : ℤ)) +
              if (rank j).val < (rank i).val then (n : ℤ) else 0) :=
          Finset.sum_congr rfl (fun j hj => hdist_z i j (Finset.mem_erase.mp hj).1.symm)
        rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : Finset.univ.sum (fun i : Fin n => (out i).sum (fun j => ((rank j).val : ℤ))) =
          (d : ℤ) * Finset.univ.sum (fun j : Fin n => ((rank j).val : ℤ)) := by
        have h1a : ∀ i : Fin n, (out i).sum (fun j => ((rank j).val : ℤ)) =
            Finset.univ.sum (fun j : Fin n => if j ∈ out i then ((rank j).val : ℤ) else 0) := by
          intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
        simp_rw [h1a]
        rw [Finset.sum_comm]
        have h1b : ∀ j : Fin n, Finset.univ.sum (fun i : Fin n => if j ∈ out i then ((rank j).val : ℤ) else 0) =
            (d : ℤ) * ((rank j).val : ℤ) := by
          intro j
          rw [← Finset.sum_filter, Finset.sum_const, hindeg j, nsmul_eq_mul]
        simp_rw [h1b, ← Finset.mul_sum]
      have h2 : Finset.univ.sum (fun i : Fin n => (out i).sum (fun _ => ((rank i).val : ℤ))) =
          (d : ℤ) * Finset.univ.sum (fun i : Fin n => ((rank i).val : ℤ)) := by
        have h2a : ∀ i : Fin n, (out i).sum (fun _ => ((rank i).val : ℤ)) = (d : ℤ) * ((rank i).val : ℤ) := by
          intro i; rw [Finset.sum_const, hout_eq i, nsmul_eq_mul]
        simp_rw [h2a, ← Finset.mul_sum]
      rw [h1, h2, sub_self, zero_add, ← Finset.mul_sum]
    have hnat : Finset.univ.sum (fun i : Fin n => (out i).sum (fun j => dist i j)) =
        n * Finset.univ.sum (fun i : Fin n =>
          ((out i).filter (fun j => (rank j).val < (rank i).val)).card) := by
      exact_mod_cast hz
    rw [hnat]
    exact Nat.mul_le_mul_left n hback_le
  let missSet : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ A i)
  let extraSet : Fin n → Finset (Fin n) := fun i => (out i).filter (fun j => d < dist i j)
  let keepSet : Fin n → Finset (Fin n) := fun i => (out i).filter (fun j => dist i j ≤ d)
  let nearSet : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d)
  let Excess : Fin n → Nat := fun i =>
    (extraSet i).sum (fun j => dist i j - d) + (missSet i).sum (fun j => d - dist i j)
  have hdist_inj : ∀ i : Fin n, Set.InjOn (dist i) (Finset.univ.erase i : Set (Fin n)) := by
    intro i j1 hj1 j2 hj2 heq
    have hne1 : i ≠ j1 := (Finset.mem_erase.mp (Finset.mem_coe.mp hj1)).1.symm
    have hne2 : i ≠ j2 := (Finset.mem_erase.mp (Finset.mem_coe.mp hj2)).1.symm
    have h1 := hdist_z i j1 hne1
    have h2 := hdist_z i j2 hne2
    have hjeq : (dist i j1 : ℤ) = (dist i j2 : ℤ) := by exact_mod_cast heq
    have hi := (rank i).isLt
    have hj1' := (rank j1).isLt
    have hj2' := (rank j2).isLt
    have hreq : (rank j1).val = (rank j2).val := by
      split_ifs at h1 h2 <;> omega
    exact rank.injective (Fin.ext hreq)
  have hnear_img : ∀ i : Fin n, (nearSet i).image (dist i) = Finset.Icc 1 d := by
    intro i
    ext k
    simp only [nearSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨hne, hle⟩, rfl⟩
      refine ⟨?_, hle⟩
      have h1 := hdist_z i j hne
      have hi := (rank i).isLt
      have hj := (rank j).isLt
      have hrne : (rank i).val ≠ (rank j).val := fun h => hne (rank.injective (Fin.ext h))
      split_ifs at h1 <;> omega
    · rintro ⟨hk1, hkd⟩
      let j := rank.symm ⟨((rank i).val + k) % n, Nat.mod_lt _ hn_pos⟩
      have hdj : dist i j = k := by
        dsimp [dist, j]
        rw [Equiv.apply_symm_apply]
        dsimp only
        have hi := (rank i).isLt
        by_cases hlt : (rank i).val + k < n
        · rw [Nat.mod_eq_of_lt hlt]
          have : (rank i).val + k + n - (rank i).val = k + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have heq : ((rank i).val + k) % n = (rank i).val + k - n := by
            have : (rank i).val + k = ((rank i).val + k - n) + n := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [heq]
          have : (rank i).val + k - n + n - (rank i).val = k := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      have hne : i ≠ j := by
        intro heq
        rw [← heq] at hdj
        have : dist i i = 0 := by dsimp [dist]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
        omega
      exact ⟨j, ⟨hne, by omega⟩, hdj⟩
  have hrow : ∀ i : Fin n,
      (out i).sum (fun j => dist i j) = (d + 1).choose 2 + Excess i ∧
      (missSet i).card ^ 2 ≤ Excess i ∧
      (missSet i).sum (fun j => d + 1 - dist i j) ≤ Excess i := by
    intro i
    have hnear_sub : nearSet i ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1.symm, Finset.mem_univ j⟩
    have hnear_card : (nearSet i).card = d := by
      have hci := Finset.card_image_of_injOn ((hdist_inj i).mono (Finset.coe_subset.mpr hnear_sub))
      rw [hnear_img i, Nat.card_Icc] at hci
      omega
    have hnear_sum : (nearSet i).sum (fun j => dist i j) = (d + 1).choose 2 := by
      have hsi := Finset.sum_image (f := id) (g := dist i)
        (fun a ha b hb h => hdist_inj i (hnear_sub ha) (hnear_sub hb) h)
      rw [hnear_img i, sum_Icc_one] at hsi
      exact hsi.symm
    have hnear_split : nearSet i = keepSet i ∪ missSet i := by
      ext j
      simp only [nearSet, keepSet, missSet, out, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hle⟩
        by_cases hjA : j ∈ A i
        · left; exact ⟨⟨hne.symm, hjA⟩, hle⟩
        · right; exact ⟨hne, hle, hjA⟩
      · rintro (⟨⟨hne, _⟩, hle⟩ | ⟨hne, hle, _⟩)
        · exact ⟨hne.symm, hle⟩
        · exact ⟨hne, hle⟩
    have hnear_disj : Disjoint (keepSet i) (missSet i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [keepSet, missSet, out, Finset.mem_filter, Finset.mem_erase] at h1 h2
      exact h2.2.2.2 h1.1.2
    have hout_split : out i = keepSet i ∪ extraSet i := by
      ext j
      simp only [keepSet, extraSet, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        by_cases hle : dist i j ≤ d
        · left; exact ⟨hj, hle⟩
        · right; exact ⟨hj, by omega⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hout_disj : Disjoint (keepSet i) (extraSet i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [keepSet, extraSet, Finset.mem_filter] at h1 h2
      omega
    have hcard_me : (missSet i).card = (extraSet i).card := by
      have h1 : (nearSet i).card = (keepSet i).card + (missSet i).card := by
        rw [hnear_split, Finset.card_union_of_disjoint hnear_disj]
      have h2 : (out i).card = (keepSet i).card + (extraSet i).card := by
        rw [hout_split, Finset.card_union_of_disjoint hout_disj]
      have h3 := hout_eq i
      dsimp only [out] at h2
      omega
    have hsum_out : (out i).sum (fun j => dist i j) =
        (keepSet i).sum (fun j => dist i j) + (extraSet i).sum (fun j => dist i j) := by
      rw [hout_split, Finset.sum_union hout_disj]
    have hsum_near : (nearSet i).sum (fun j => dist i j) =
        (keepSet i).sum (fun j => dist i j) + (missSet i).sum (fun j => dist i j) := by
      rw [hnear_split, Finset.sum_union hnear_disj]
    have hextra_decomp : (extraSet i).sum (fun j => dist i j) =
        (extraSet i).card * d + (extraSet i).sum (fun j => dist i j - d) := by
      have h1 : (extraSet i).sum (fun j => dist i j) =
          (extraSet i).sum (fun j => d + (dist i j - d)) :=
        Finset.sum_congr rfl (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hmiss_decomp : (missSet i).sum (fun j => dist i j) +
        (missSet i).sum (fun j => d - dist i j) = (missSet i).card * d := by
      rw [← Finset.sum_add_distrib]
      have h1 : (missSet i).sum (fun j => dist i j + (d - dist i j)) = (missSet i).sum (fun _ => d) :=
        Finset.sum_congr rfl (fun j hj => by have := (Finset.mem_filter.mp hj).2.2.1; omega)
      rw [h1, Finset.sum_const, smul_eq_mul]
    have hrow_eq : (out i).sum (fun j => dist i j) = (d + 1).choose 2 + Excess i := by
      rw [← hcard_me] at hextra_decomp
      dsimp only [Excess]
      omega
    let m := (missSet i).card
    have hS1_ge : m + (Finset.range m).sum id ≤ (extraSet i).sum (fun j => dist i j - d) := by
      let S1 := (extraSet i).image (fun j => dist i j - d - 1)
      have hinj1 : Set.InjOn (fun j => dist i j - d - 1) (extraSet i : Set (Fin n)) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        have hda : dist i a = dist i b := by have := ha'.2; have := hb'.2; omega
        exact hdist_inj i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha'.1).1, Finset.mem_univ a⟩)
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb'.1).1, Finset.mem_univ b⟩) hda
      have hS1_card : S1.card = m := by
        rw [Finset.card_image_of_injOn hinj1, ← hcard_me]
      have hS1_sum : S1.sum id = (extraSet i).sum (fun j => dist i j - d - 1) :=
        Finset.sum_image (fun a ha b hb h => hinj1 ha hb h)
      have h1 : (extraSet i).sum (fun j => dist i j - d) =
          m + (extraSet i).sum (fun j => dist i j - d - 1) := by
        have hstep : (extraSet i).sum (fun j => dist i j - d) =
            (extraSet i).sum (fun j => 1 + (dist i j - d - 1)) :=
          Finset.sum_congr rfl (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
        rw [hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hcard_me]
      have h2 := sum_id_ge_range S1
      rw [hS1_card, hS1_sum] at h2
      omega
    have hS2_ge : (Finset.range m).sum id ≤ (missSet i).sum (fun j => d - dist i j) := by
      let S2 := (missSet i).image (fun j => d - dist i j)
      have hinj2 : Set.InjOn (fun j => d - dist i j) (missSet i : Set (Fin n)) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        have hda : dist i a = dist i b := by have := ha'.2.2.1; have := hb'.2.2.1; omega
        exact hdist_inj i (Finset.mem_erase.mpr ⟨ha'.2.1.symm, Finset.mem_univ a⟩)
          (Finset.mem_erase.mpr ⟨hb'.2.1.symm, Finset.mem_univ b⟩) hda
      have hS2_card : S2.card = m := Finset.card_image_of_injOn hinj2
      have hS2_sum : S2.sum id = (missSet i).sum (fun j => d - dist i j) :=
        Finset.sum_image (fun a ha b hb h => hinj2 ha hb h)
      have h2 := sum_id_ge_range S2
      rw [hS2_card, hS2_sum] at h2
      exact h2
    have hsq : m ^ 2 ≤ Excess i := by
      have htri := sum_range_two m
      dsimp only [Excess]
      omega
    have hW_le : (missSet i).sum (fun j => d + 1 - dist i j) ≤ Excess i := by
      have hW_eq : (missSet i).sum (fun j => d + 1 - dist i j) =
          m + (missSet i).sum (fun j => d - dist i j) := by
        have hstep : (missSet i).sum (fun j => d + 1 - dist i j) =
            (missSet i).sum (fun j => 1 + (d - dist i j)) :=
          Finset.sum_congr rfl (fun j hj => by have := (Finset.mem_filter.mp hj).2.2.1; omega)
        rw [hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      dsimp only [Excess]
      omega
    exact ⟨hrow_eq, hsq, hW_le⟩
  have hsum_excess : Finset.univ.sum Excess ≤ n * e := by
    have h1 : Finset.univ.sum (fun i : Fin n => (out i).sum (fun j => dist i j)) =
        n * (d + 1).choose 2 + Finset.univ.sum Excess := by
      calc Finset.univ.sum (fun i : Fin n => (out i).sum (fun j => dist i j))
          = Finset.univ.sum (fun i : Fin n => (d + 1).choose 2 + Excess i) :=
            Finset.sum_congr rfl (fun i _ => (hrow i).1)
        _ = Finset.univ.sum (fun _ : Fin n => (d + 1).choose 2) + Finset.univ.sum Excess :=
            Finset.sum_add_distrib
        _ = n * (d + 1).choose 2 + Finset.univ.sum Excess := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmul : n * ((d + 1).choose 2 + e) = n * (d + 1).choose 2 + n * e := Nat.mul_add _ _ _
    omega
  refine ⟨le_trans (Finset.sum_le_sum (fun i _ => (hrow i).2.1)) hsum_excess,
    le_trans (Finset.sum_le_sum (fun i _ => (hrow i).2.2)) hsum_excess⟩

private def cycSupp {n : Nat} (hn : 0 < n) (rank : Fin n ≃ Fin n) (j s : Nat) :
    Finset (Fin (2 * n)) :=
  (Finset.range (2 ^ j)).image (fun t =>
    ⟨2 * (rank.symm ⟨(s + t) % n, Nat.mod_lt _ hn⟩).val, by omega⟩)

private lemma buildIntervals {n h : Nat} (hn : 0 < n) (hh : 1 ≤ h) (rank : Fin n ≃ Fin n) :
    ∀ jmax : Nat, jmax < h →
      ∃ (B : Built (2 * n) h) (I : ∀ j : Fin (jmax + 1), Fin n → Nat),
        B.gates.length = jmax * n ∧
        ∀ j : Fin (jmax + 1), ∀ s : Fin n,
          I j s < 2 * n + B.gates.length ∧
          B.lvl (I j s) ≤ j.val ∧
          B.supp (I j s) = cycSupp hn rank j.val s.val := by
  intro jmax
  induction jmax with
  | zero =>
      intro _
      let B0 := Built.init (2 * n) h
      let I0 : Fin 1 → Fin n → Nat := fun _ s => 2 * (rank.symm s).val
      refine ⟨B0, I0, by simp [B0, Built.init], fun j s => ?_⟩
      have hj0 : j.val = 0 := by have := j.isLt; omega
      have hlt : I0 j s < 2 * n := by dsimp [I0]; omega
      refine ⟨by simp [B0, Built.init]; omega, by rw [B0.hLvl0 _ hlt]; exact Nat.zero_le _, ?_⟩
      rw [B0.hSupp0 _ hlt]
      dsimp [cycSupp, I0]
      rw [hj0, Nat.pow_zero, Finset.range_one, Finset.image_singleton]
      congr 1
      apply Fin.ext
      dsimp only
      have : (s.val + 0) % n = s.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt s.isLt]
      have hfeq : (⟨(s.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = s := Fin.ext this
      rw [hfeq]
  | succ j1 ih =>
      intro hj1
      rcases ih (by omega) with ⟨B1, I1, hLen1, hSp1⟩
      let j1f : Fin (j1 + 1) := ⟨j1, by omega⟩
      let u : Fin n → Nat := fun s => I1 j1f s
      let v : Fin n → Nat := fun s => I1 j1f ⟨(s.val + 2 ^ j1) % n, Nat.mod_lt _ hn⟩
      rcases pushOrArray n B1 u v
        (fun s => by have h1 := hSp1 j1f s; exact ⟨h1.1, by have := h1.2.1; dsimp [u, j1f] at *; omega⟩)
        (fun s => by
          have h1 := hSp1 j1f ⟨(s.val + 2 ^ j1) % n, Nat.mod_lt _ hn⟩
          exact ⟨h1.1, by have := h1.2.1; dsimp [v, j1f] at *; omega⟩) with
        ⟨B2, Inew, hE2, hLen2, hSpNew⟩
      let I2 : Fin (j1 + 2) → Fin n → Nat := fun j s =>
        if hlt : j.val < j1 + 1 then I1 ⟨j.val, hlt⟩ s else Inew s
      refine ⟨B2, I2, by rw [hLen2, hLen1]; ring, fun j s => ?_⟩
      by_cases hlt : j.val < j1 + 1
      · simp only [I2, hlt, ↓reduceDIte]
        have h1 := hSp1 ⟨j.val, hlt⟩ s
        refine ⟨by have := hE2.1; omega, ?_, ?_⟩
        · rw [(hE2.2 _ h1.1).1]; exact h1.2.1
        · rw [(hE2.2 _ h1.1).2]; exact h1.2.2
      · have hjeq : j.val = j1 + 1 := by have := j.isLt; omega
        simp only [I2, hlt, ↓reduceDIte]
        have hsp := hSpNew s
        have hu := hSp1 j1f s
        have hv := hSp1 j1f ⟨(s.val + 2 ^ j1) % n, Nat.mod_lt _ hn⟩
        refine ⟨hsp.1, ?_, ?_⟩
        · rw [hsp.2.1]; have := hu.2.1; have := hv.2.1; dsimp only [u, v, j1f] at *; omega
        · rw [hsp.2.2]; dsimp only [u, v]; rw [hu.2.2, hv.2.2]
          dsimp only [cycSupp, j1f]
          rw [hjeq]
          ext l
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
          have h2p : 2 ^ (j1 + 1) = 2 ^ j1 + 2 ^ j1 := by rw [Nat.pow_succ]; ring
          constructor
          · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
            · exact ⟨t, by omega, rfl⟩
            · refine ⟨2 ^ j1 + t, by omega, ?_⟩
              apply Fin.ext; dsimp only
              have hmod : ((s.val + 2 ^ j1) % n + t) % n = (s.val + (2 ^ j1 + t)) % n := by
                rw [Nat.mod_add_mod, Nat.add_assoc]
              have hfeq : (⟨(s.val + (2 ^ j1 + t)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                  ⟨((s.val + 2 ^ j1) % n + t) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod.symm
              rw [hfeq]
          · rintro ⟨t, ht, rfl⟩
            by_cases ht1 : t < 2 ^ j1
            · left; exact ⟨t, ht1, rfl⟩
            · right
              refine ⟨t - 2 ^ j1, by omega, ?_⟩
              apply Fin.ext; dsimp only
              have hmod : ((s.val + 2 ^ j1) % n + (t - 2 ^ j1)) % n = (s.val + t) % n := by
                rw [Nat.mod_add_mod]
                have : s.val + 2 ^ j1 + (t - 2 ^ j1) = s.val + t := by omega
                rw [this]
              have hfeq : (⟨((s.val + 2 ^ j1) % n + (t - 2 ^ j1)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                  ⟨(s.val + t) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
              rw [hfeq]

private lemma buildRowTree {n d h : Nat} (hn : n = 2 * d + 1) (hd : 1 ≤ d) (hdh : d + 1 ≤ 2 ^ h)
    (rank : Fin n ≃ Fin n)
    (B : Built (2 * n) h)
    (I : ∀ j : Fin h, Fin n → Nat)
    (hI : ∀ j : Fin h, ∀ s : Fin n,
      I j s < 2 * n + B.gates.length ∧
      B.lvl (I j s) ≤ j.val ∧
      B.supp (I j s) = cycSupp (by omega : 0 < n) rank j.val s.val)
    (i : Fin n)
    (X : Finset (Fin (d + 1)))
    (leaf : Fin (d + 1) → Fin (2 * n))
    (hleaf_def : ∀ x : Fin (d + 1), 1 ≤ x.val → x ∉ X →
      leaf x = ⟨2 * (rank.symm ⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ (by omega)⟩).val, by omega⟩) :
    let Active : Nat → Finset Nat := fun j' =>
      (Finset.range (d / 2 ^ j' + 1)).filter (fun c' =>
        c' = 0 ∨ d + 1 < (c' + 1) * 2 ^ j' ∨
        ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j')
    let descActive : Nat → Nat → Nat := fun j c =>
      (Finset.Icc 1 j).sum (fun j' =>
        ((Active j').filter (fun c' => c * 2 ^ (j - j') ≤ c' ∧ c' < (c + 1) * 2 ^ (j - j'))).card)
    let blockSupp : Nat → Nat → Finset (Fin (2 * n)) := fun j c =>
      (Finset.univ.filter (fun x : Fin (d + 1) => c * 2 ^ j ≤ x.val ∧ x.val < (c + 1) * 2 ^ j)).image leaf
    ∀ j : Nat, j ≤ h → ∀ (Bcur : Built (2 * n) h), Extends B Bcur →
      ∀ c : Nat, c * 2 ^ j ≤ d →
        ∃ (B' : Built (2 * n) h) (w : Nat),
          Extends Bcur B' ∧
          B'.gates.length ≤ Bcur.gates.length + descActive j c ∧
          w < 2 * n + B'.gates.length ∧
          B'.lvl w ≤ j ∧
          B'.supp w = blockSupp j c := by
  classical
  have hn_pos : 0 < n := by omega
  intro Active descActive blockSupp j
  induction j with
  | zero =>
      intro _ Bcur _ c hc
      have hcd : c ≤ d := by simpa using hc
      let x0 : Fin (d + 1) := ⟨c, by omega⟩
      refine ⟨Bcur, (leaf x0).val, Extends.refl Bcur, by simp [descActive],
        by have := (leaf x0).isLt; omega, ?_, ?_⟩
      · rw [Bcur.hLvl0 _ (leaf x0).isLt]
      · rw [Bcur.hSupp0 _ (leaf x0).isLt]
        dsimp only [blockSupp]
        have hfilt : Finset.univ.filter (fun x : Fin (d + 1) => c * 2 ^ 0 ≤ x.val ∧ x.val < (c + 1) * 2 ^ 0) = {x0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, x0, Nat.pow_zero, mul_one]
          omega
        rw [hfilt, Finset.image_singleton]
  | succ j ih =>
      intro hjh Bcur hEB c hc
      have h2p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; ring
      have h2pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      by_cases hact : c ∈ Active (j + 1)
      · have hdesc_eq : descActive (j + 1) c = descActive j (2 * c) + descActive j (2 * c + 1) + 1 := by
          dsimp only [descActive]
          have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
            ext j'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
          rw [hIcc, Finset.sum_insert hnot]
          have htop : ((Active (j + 1)).filter (fun c' =>
              c * 2 ^ (j + 1 - (j + 1)) ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - (j + 1)))).card = 1 := by
            have heq : (Active (j + 1)).filter (fun c' =>
                c * 2 ^ (j + 1 - (j + 1)) ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - (j + 1))) = {c} := by
              ext c'
              simp only [Finset.mem_filter, Finset.mem_singleton, Nat.sub_self, Nat.pow_zero, mul_one]
              constructor
              · rintro ⟨_, h1, h2⟩; omega
              · rintro rfl; exact ⟨hact, le_refl _, Nat.lt_succ_self _⟩
            rw [heq, Finset.card_singleton]
          have hbot : (Finset.Icc 1 j).sum (fun j' =>
              ((Active j').filter (fun c' => c * 2 ^ (j + 1 - j') ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - j'))).card) =
              (Finset.Icc 1 j).sum (fun j' =>
                ((Active j').filter (fun c' => (2 * c) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1) * 2 ^ (j - j'))).card) +
              (Finset.Icc 1 j).sum (fun j' =>
                ((Active j').filter (fun c' => (2 * c + 1) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1 + 1) * 2 ^ (j - j'))).card) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j' hj' => ?_)
            have hj'le : j' ≤ j := (Finset.mem_Icc.mp hj').2
            have hpow : 2 ^ (j + 1 - j') = 2 * 2 ^ (j - j') := by
              have : j + 1 - j' = (j - j') + 1 := by omega
              rw [this, Nat.pow_succ]; ring
            have hlo : c * 2 ^ (j + 1 - j') = (2 * c) * 2 ^ (j - j') := by rw [hpow]; ring
            have hhi : (c + 1) * 2 ^ (j + 1 - j') = (2 * c + 1 + 1) * 2 ^ (j - j') := by rw [hpow]; ring
            have hmid_le1 : (2 * c) * 2 ^ (j - j') ≤ (2 * c + 1) * 2 ^ (j - j') :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            have hmid_le2 : (2 * c + 1) * 2 ^ (j - j') ≤ (2 * c + 1 + 1) * 2 ^ (j - j') :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            have hspl : (Active j').filter (fun c' => c * 2 ^ (j + 1 - j') ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - j')) =
                (Active j').filter (fun c' => (2 * c) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1) * 2 ^ (j - j')) ∪
                (Active j').filter (fun c' => (2 * c + 1) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1 + 1) * 2 ^ (j - j')) := by
              ext c'
              simp only [Finset.mem_union, Finset.mem_filter, hlo, hhi]
              constructor
              · rintro ⟨ha, h1, h2⟩
                by_cases hm : c' < (2 * c + 1) * 2 ^ (j - j')
                · left; exact ⟨ha, h1, hm⟩
                · right; exact ⟨ha, Nat.le_of_not_lt hm, h2⟩
              · rintro (⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩)
                · exact ⟨ha, h1, lt_of_lt_of_le h2 hmid_le2⟩
                · exact ⟨ha, le_trans hmid_le1 h1, h2⟩
            have hdisj : Disjoint
                ((Active j').filter (fun c' => (2 * c) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1) * 2 ^ (j - j')))
                ((Active j').filter (fun c' => (2 * c + 1) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1 + 1) * 2 ^ (j - j'))) := by
              rw [Finset.disjoint_left]
              intro c' h1 h2
              simp only [Finset.mem_filter] at h1 h2
              omega
            rw [hspl, Finset.card_union_of_disjoint hdisj]
          rw [htop, hbot]
          omega
        have hcL : (2 * c) * 2 ^ j ≤ d := by
          have : (2 * c) * 2 ^ j = c * 2 ^ (j + 1) := by rw [h2p]; ring
          omega
        by_cases hcR : (2 * c + 1) * 2 ^ j ≤ d
        · rcases ih (by omega) Bcur hEB (2 * c) hcL with ⟨B1, w1, hE1, hSz1, hw1, hlvl1, hsupp1⟩
          rcases ih (by omega) B1 (hEB.trans hE1) (2 * c + 1) hcR with ⟨B2, w2, hE2, hSz2, hw2, hlvl2, hsupp2⟩
          have hw1' : w1 < 2 * n + B2.gates.length := by have := hE2.1; omega
          have hlu : B2.lvl w1 < h := by rw [(hE2.2 w1 hw1).1]; omega
          have hlv : B2.lvl w2 < h := by omega
          let B3 := B2.pushOr w1 w2 hw1' hw2 hlu hlv
          have hE3 : Extends B2 B3 := Extends.pushOr B2 _ _ _ _ _ _
          have hLen3 : B3.gates.length = B2.gates.length + 1 := pushOr_len B2 _ _ _ _ _ _
          refine ⟨B3, 2 * n + B2.gates.length, (hE1.trans hE2).trans hE3, by omega, by omega, ?_, ?_⟩
          · dsimp [B3]; rw [pushOr_new_lvl, (hE2.2 w1 hw1).1]; omega
          · dsimp [B3]; rw [pushOr_new_supp, (hE2.2 w1 hw1).2, hsupp1, hsupp2]
            dsimp only [blockSupp]
            rw [← Finset.image_union]
            congr 1
            have hlo : c * 2 ^ (j + 1) = (2 * c) * 2 ^ j := by rw [h2p]; ring
            have hhi : (c + 1) * 2 ^ (j + 1) = (2 * c + 1 + 1) * 2 ^ j := by rw [h2p]; ring
            have hmid1 : (2 * c) * 2 ^ j ≤ (2 * c + 1) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.le_succ _)
            have hmid2 : (2 * c + 1) * 2 ^ j ≤ (2 * c + 1 + 1) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.le_succ _)
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hlo, hhi]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, lt_of_lt_of_le h2 hmid2⟩
              · exact ⟨le_trans hmid1 h1, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hm : x.val < (2 * c + 1) * 2 ^ j
              · left; exact ⟨h1, hm⟩
              · right; exact ⟨Nat.le_of_not_lt hm, h2⟩
        · rcases ih (by omega) Bcur hEB (2 * c) hcL with ⟨B1, w1, hE1, hSz1, hw1, hlvl1, hsupp1⟩
          refine ⟨B1, w1, hE1, by omega, hw1, by omega, ?_⟩
          rw [hsupp1]
          dsimp only [blockSupp]
          congr 1
          have hlo : c * 2 ^ (j + 1) = (2 * c) * 2 ^ j := by rw [h2p]; ring
          have hhi : (c + 1) * 2 ^ (j + 1) = (2 * c + 1 + 1) * 2 ^ j := by rw [h2p]; ring
          have hmid2 : (2 * c + 1) * 2 ^ j ≤ (2 * c + 1 + 1) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.le_succ _)
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlo, hhi]
          have hxd : x.val ≤ d := by have := x.isLt; omega
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le h2 hmid2⟩
          · rintro ⟨h1, _⟩; exact ⟨h1, by omega⟩
      · have hcrange : c ∈ Finset.range (d / 2 ^ (j + 1) + 1) := by
          rw [Finset.mem_range]
          have hle : c ≤ d / 2 ^ (j + 1) :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos (j + 1))).mpr hc
          omega
        simp only [Active, Finset.mem_filter, hcrange, true_and, not_or] at hact
        rcases hact with ⟨hc_ne0, hc_full_not, hnoX⟩
        have hc_full : (c + 1) * 2 ^ (j + 1) ≤ d + 1 := Nat.le_of_not_lt hc_full_not
        have hj1_lt_h : j + 1 < h := by
          by_contra hge
          have heq : j + 1 = h := by omega
          rw [heq] at hc
          have h1 : 1 * 2 ^ h ≤ c * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
          omega
        let s : Fin n := ⟨((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n, Nat.mod_lt _ hn_pos⟩
        let jf : Fin h := ⟨j + 1, hj1_lt_h⟩
        have hIj := hI jf s
        refine ⟨Bcur, I jf s, Extends.refl Bcur, by omega, by have := hEB.1; omega, ?_, ?_⟩
        · rw [(hEB.2 _ hIj.1).1]; exact hIj.2.1
        · rw [(hEB.2 _ hIj.1).2, hIj.2.2]
          dsimp only [cycSupp, blockSupp, jf, s]
          ext l
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩
            let xv := (c + 1) * 2 ^ (j + 1) - 1 - t
            have hxv_lo : c * 2 ^ (j + 1) ≤ xv := by
              have h1 : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              dsimp [xv]; omega
            have hxv_hi : xv < (c + 1) * 2 ^ (j + 1) := by
              have h1 : 1 ≤ (c + 1) * 2 ^ (j + 1) := by
                have := Nat.one_le_two_pow (n := j + 1); nlinarith
              dsimp [xv]; omega
            let x : Fin (d + 1) := ⟨xv, by omega⟩
            have hx1 : 1 ≤ x.val := by
              have := Nat.one_le_two_pow (n := j + 1)
              have h1 : 1 * 2 ^ (j + 1) ≤ c * 2 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
              dsimp [x]; omega
            have hxnot : x ∉ X := by
              intro hxX
              exact hnoX ⟨x, hxX, hxv_lo, hxv_hi⟩
            refine ⟨x, ⟨hxv_lo, hxv_hi⟩, ?_⟩
            rw [hleaf_def x hx1 hxnot]
            apply Fin.ext; dsimp only
            have hmod : (((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n =
                ((rank i).val + (d + 1 - x.val)) % n := by
              rw [Nat.mod_add_mod]
              congr 1
              have h1 : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              dsimp [x, xv]
              omega
            have hfeq : (⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨(((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n, Nat.mod_lt _ hn_pos⟩ :=
              Fin.ext hmod.symm
            rw [hfeq]
          · rintro ⟨x, ⟨hxlo, hxhi⟩, rfl⟩
            have hx1 : 1 ≤ x.val := by
              have := Nat.one_le_two_pow (n := j + 1)
              have h1 : 1 * 2 ^ (j + 1) ≤ c * 2 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hxnot : x ∉ X := fun hxX => hnoX ⟨x, hxX, hxlo, hxhi⟩
            rw [hleaf_def x hx1 hxnot]
            let t := (c + 1) * 2 ^ (j + 1) - 1 - x.val
            have ht : t < 2 ^ (j + 1) := by
              have h1 : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              dsimp [t]; omega
            refine ⟨t, ht, ?_⟩
            apply Fin.ext; dsimp only
            have hmod : (((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n =
                ((rank i).val + (d + 1 - x.val)) % n := by
              rw [Nat.mod_add_mod]
              congr 1
              dsimp [t]
              omega
            have hfeq : (⟨(((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ hn_pos⟩ :=
              Fin.ext hmod
            rw [hfeq]

private lemma compile_row {n d h : Nat} (hn : n = 2 * d + 1) (hd : 1 ≤ d) (hdh : d + 1 ≤ 2 ^ h)
    (A : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ A i)
    (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : Fits n (fun _ => A))
    (rank : Fin n ≃ Fin n)
    (B : Built (2 * n) h)
    (I : ∀ j : Fin h, Fin n → Nat)
    (hI : ∀ j : Fin h, ∀ s : Fin n,
      I j s < 2 * n + B.gates.length ∧
      B.lvl (I j s) ≤ j.val ∧
      B.supp (I j s) = cycSupp (by omega : 0 < n) rank j.val s.val)
    (Bcur : Built (2 * n) h) (hEB : Extends B Bcur)
    (i : Fin n) :
    let dist := fun a b : Fin n => ((rank b).val + n - (rank a).val) % n
    let missSet := Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ A i)
    let W := missSet.sum (fun j => d + 1 - dist i j)
    ∃ (B' : Built (2 * n) h) (w : Nat) (g : Nat),
      Extends Bcur B' ∧
      B'.gates.length ≤ Bcur.gates.length + 2 * h + g ∧
      g ^ 2 ≤ 16 * W ∧
      w < 2 * n + B'.gates.length ∧
      B'.supp w = targetSupp n i (A i) := by
  classical
  have hn_pos : 0 < n := by omega
  have hh1 : 1 ≤ h := by
    by_contra h0
    have heq : h = 0 := by omega
    rw [heq, Nat.pow_zero] at hdh
    omega
  rcases tournament_regular hn A hself hcard hfits with ⟨hout_eq, _, _⟩
  let out : Fin n → Finset (Fin n) := fun a => (A a).erase a
  let dist : Fin n → Fin n → Nat := fun a b => ((rank b).val + n - (rank a).val) % n
  let missSet := Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ A i)
  let extraSet := (out i).filter (fun j => d < dist i j)
  let keepSet := (out i).filter (fun j => dist i j ≤ d)
  let vOf : Fin (d + 1) → Fin n := fun x =>
    rank.symm ⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ hn_pos⟩
  have hvOf_dist : ∀ x : Fin (d + 1), 1 ≤ x.val → dist i (vOf x) = d + 1 - x.val := by
    intro x hx1
    dsimp [dist, vOf]
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hi := (rank i).isLt
    have hxlt := x.isLt
    by_cases hlt : (rank i).val + (d + 1 - x.val) < n
    · rw [Nat.mod_eq_of_lt hlt]
      have : (rank i).val + (d + 1 - x.val) + n - (rank i).val = (d + 1 - x.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : ((rank i).val + (d + 1 - x.val)) % n = (rank i).val + (d + 1 - x.val) - n := by
        have : (rank i).val + (d + 1 - x.val) = ((rank i).val + (d + 1 - x.val) - n) + n := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [heq]
      have : (rank i).val + (d + 1 - x.val) - n + n - (rank i).val = d + 1 - x.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hvOf_ne : ∀ x : Fin (d + 1), 1 ≤ x.val → vOf x ≠ i := by
    intro x hx1 heq
    have hd1 := hvOf_dist x hx1
    rw [heq] at hd1
    have hd0 : dist i i = 0 := by dsimp [dist]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
    have := x.isLt
    omega
  have hvOf_inj : ∀ x1 x2 : Fin (d + 1), 1 ≤ x1.val → 1 ≤ x2.val → vOf x1 = vOf x2 → x1 = x2 := by
    intro x1 x2 h1 h2 heq
    have hd1 := hvOf_dist x1 h1
    have hd2 := hvOf_dist x2 h2
    rw [heq] at hd1
    have := x1.isLt
    have := x2.isLt
    exact Fin.ext (by omega)
  let X : Finset (Fin (d + 1)) := Finset.univ.filter (fun x => 1 ≤ x.val ∧ vOf x ∉ A i)
  have hX_img : X.image vOf = missSet := by
    ext j
    simp only [X, missSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx1, hxnot⟩, rfl⟩
      have hdx := hvOf_dist x hx1
      have hne := hvOf_ne x hx1
      have := x.isLt
      exact ⟨hne.symm, by omega, hxnot⟩
    · rintro ⟨hne, hle, hjnot⟩
      have hdpos : 1 ≤ dist i j := by
        have hi := (rank i).isLt
        have hj := (rank j).isLt
        have hrne : (rank i).val ≠ (rank j).val := fun h => hne (rank.injective (Fin.ext h))
        dsimp [dist]
        by_cases hlt : (rank j).val < (rank i).val
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      let x : Fin (d + 1) := ⟨d + 1 - dist i j, by omega⟩
      have hx1 : 1 ≤ x.val := by dsimp [x]; omega
      have hvx : vOf x = j := by
        dsimp [vOf, x]
        have hsub : d + 1 - (d + 1 - dist i j) = dist i j := by omega
        rw [hsub]
        have hmod : ((rank i).val + dist i j) % n = (rank j).val := by
          dsimp [dist]
          rw [Nat.add_mod_mod]
          have hi := (rank i).isLt
          have hj := (rank j).isLt
          have : (rank i).val + ((rank j).val + n - (rank i).val) = (rank j).val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hfeq : (⟨((rank i).val + dist i j) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = rank j :=
          Fin.ext hmod
        rw [hfeq, Equiv.symm_apply_apply]
      exact ⟨x, ⟨hx1, by rw [hvx]; exact hjnot⟩, hvx⟩
  have hX_card : X.card = missSet.card := by
    rw [← hX_img]
    exact (Finset.card_image_of_injOn (fun a ha b hb h =>
      hvOf_inj a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 h)).symm
  have hX_sumW : X.sum (fun x => x.val) = missSet.sum (fun j => d + 1 - dist i j) := by
    rw [← hX_img]
    rw [Finset.sum_image (fun a ha b hb h =>
      hvOf_inj a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 h)]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx1 := (Finset.mem_filter.mp hx).2.1
    rw [hvOf_dist x hx1]
    have := x.isLt
    omega
  have hkeep_img : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i)).image vOf = keepSet := by
    ext j
    simp only [keepSet, out, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hx1, hxA⟩, rfl⟩
      have hdx := hvOf_dist x hx1
      have hne := hvOf_ne x hx1
      have := x.isLt
      exact ⟨⟨hne, hxA⟩, by omega⟩
    · rintro ⟨⟨hne, hjA⟩, hle⟩
      have hdpos : 1 ≤ dist i j := by
        have hi := (rank i).isLt
        have hj := (rank j).isLt
        have hrne : (rank i).val ≠ (rank j).val := fun h => hne (rank.injective (Fin.ext h)).symm
        dsimp [dist]
        by_cases hlt : (rank j).val < (rank i).val
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      let x : Fin (d + 1) := ⟨d + 1 - dist i j, by omega⟩
      have hx1 : 1 ≤ x.val := by dsimp [x]; omega
      have hvx : vOf x = j := by
        dsimp [vOf, x]
        have hsub : d + 1 - (d + 1 - dist i j) = dist i j := by omega
        rw [hsub]
        have hmod : ((rank i).val + dist i j) % n = (rank j).val := by
          dsimp [dist]
          rw [Nat.add_mod_mod]
          have hi := (rank i).isLt
          have hj := (rank j).isLt
          have : (rank i).val + ((rank j).val + n - (rank i).val) = (rank j).val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hfeq : (⟨((rank i).val + dist i j) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = rank j :=
          Fin.ext hmod
        rw [hfeq, Equiv.symm_apply_apply]
      exact ⟨x, ⟨hx1, by rw [hvx]; exact hjA⟩, hvx⟩
  have hme_card : X.card = extraSet.card := by
    have hpos_card : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val)).card = d := by
      have heq : Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val) =
          Finset.univ.erase ⟨0, by omega⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff]
        change 1 ≤ x.val ↔ ¬ x.val = 0
        omega
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hspl1 : Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val) =
        Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i) ∪ X := by
      ext x; simp only [X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj1 : Disjoint (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i)) X := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [X, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have hkc : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i)).card = keepSet.card := by
      rw [← hkeep_img]
      exact (Finset.card_image_of_injOn (fun a ha b hb h =>
        hvOf_inj a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 h)).symm
    have hspl2 : out i = keepSet ∪ extraSet := by
      ext j; simp only [keepSet, extraSet, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        by_cases hle : dist i j ≤ d
        · left; exact ⟨hj, hle⟩
        · right; exact ⟨hj, by omega⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hdisj2 : Disjoint keepSet extraSet := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [keepSet, extraSet, Finset.mem_filter] at h1 h2; omega
    have h1 : d = keepSet.card + X.card := by
      have ha : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val)).card = keepSet.card + X.card := by
        rw [hspl1, Finset.card_union_of_disjoint hdisj1, hkc]
      omega
    have h2 : d = keepSet.card + extraSet.card := by
      have ha : (out i).card = keepSet.card + extraSet.card := by
        rw [hspl2, Finset.card_union_of_disjoint hdisj2]
      have hb := hout_eq i
      dsimp only [out] at ha
      omega
    omega
  have hcard_eq : Fintype.card { x : Fin (d + 1) // x ∈ X } = Fintype.card { y : Fin n // y ∈ extraSet } := by
    simp only [Fintype.card_coe, hme_card]
  let φ : { x : Fin (d + 1) // x ∈ X } ≃ { y : Fin n // y ∈ extraSet } := Fintype.equivOfCardEq hcard_eq
  let leaf : Fin (d + 1) → Fin (2 * n) := fun x =>
    if hx0 : x.val = 0 then ⟨2 * i.val + 1, by omega⟩
    else if hx : x ∈ X then ⟨2 * (φ ⟨x, hx⟩).1.val, by omega⟩
    else ⟨2 * (vOf x).val, by omega⟩
  have hleaf_def : ∀ x : Fin (d + 1), 1 ≤ x.val → x ∉ X →
      leaf x = ⟨2 * (vOf x).val, by omega⟩ := by
    intro x hx1 hxnot
    have hx0 : x.val ≠ 0 := by omega
    simp only [leaf, hx0, hxnot, ↓reduceDIte]
  rcases buildRowTree hn hd hdh rank B I hI i X leaf hleaf_def h (le_refl h) Bcur hEB 0 (by omega) with
    ⟨B', w, hE', hSz', hw, _, hsupp⟩
  let Active : Nat → Finset Nat := fun j' =>
    (Finset.range (d / 2 ^ j' + 1)).filter (fun c' =>
      c' = 0 ∨ d + 1 < (c' + 1) * 2 ^ j' ∨
      ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j')
  let T : Nat → Finset Nat := fun j' =>
    (Finset.range (d / 2 ^ j' + 1)).filter (fun c' =>
      1 ≤ c' ∧ ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j')
  have hdesc_eq : (Finset.Icc 1 h).sum (fun j' =>
      ((Active j').filter (fun c' => 0 * 2 ^ (h - j') ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - j'))).card) ≤
      2 * h + (Finset.Ico 1 h).sum (fun j' => (T j').card) := by
    have hIcc : Finset.Icc 1 h = insert h (Finset.Ico 1 h) := by
      ext j'; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : h ∉ Finset.Ico 1 h := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have htop : ((Active h).filter (fun c' => 0 * 2 ^ (h - h) ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - h))).card ≤ 1 := by
      have hsub : (Active h).filter (fun c' => 0 * 2 ^ (h - h) ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - h)) ⊆ {0} := by
        intro c' hc'
        simp only [Finset.mem_filter, Finset.mem_singleton, Nat.sub_self, Nat.pow_zero] at hc' ⊢
        omega
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hmid : (Finset.Ico 1 h).sum (fun j' =>
        ((Active j').filter (fun c' => 0 * 2 ^ (h - j') ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - j'))).card) ≤
        (Finset.Ico 1 h).sum (fun j' => 2 + (T j').card) := by
      refine Finset.sum_le_sum (fun j' _ => ?_)
      refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
      have hsub : Active j' ⊆ insert 0 (insert (d / 2 ^ j') (T j')) := by
        intro c' hc'
        simp only [Active, T, Finset.mem_filter, Finset.mem_insert, Finset.mem_range] at hc' ⊢
        rcases hc' with ⟨hcr, rfl | hgt | hex⟩
        · left; rfl
        · right; left
          have h1 : c' * 2 ^ j' ≤ d := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j')).mp (by omega)
          have h2 : d / 2 ^ j' < c' + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          omega
        · by_cases hc0 : c' = 0
          · left; exact hc0
          · right; right; exact ⟨hcr, by omega, hex⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le 0 (insert (d / 2 ^ j') (T j'))
      have h3 := Finset.card_insert_le (d / 2 ^ j') (T j')
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hmid
    omega
  have hT_bound : ∀ j', 1 ≤ j' →
      2 ^ (j' - 1) * (T j').card * ((T j').card + 1) ≤ missSet.sum (fun j => d + 1 - dist i j) := by
    intro j' hj'
    rw [← hX_sumW]
    have hchoose : ∀ c' ∈ T j', ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j' := by
      intro c' hc'
      exact (Finset.mem_filter.mp hc').2.2
    choose xOf hxOf_mem hxOf_lo hxOf_hi using hchoose
    let xMap : Nat → Fin (d + 1) := fun c' => if hc' : c' ∈ T j' then xOf c' hc' else ⟨0, by omega⟩
    have hxMap_inj : Set.InjOn xMap (T j' : Set Nat) := by
      intro a ha b hb heq
      have ha' : a ∈ T j' := Finset.mem_coe.mp ha
      have hb' : b ∈ T j' := Finset.mem_coe.mp hb
      dsimp only [xMap] at heq
      simp only [ha', hb', ↓reduceDIte] at heq
      have hlo1 := hxOf_lo a ha'
      have hhi1 := hxOf_hi a ha'
      have hlo2 := hxOf_lo b hb'
      have hhi2 := hxOf_hi b hb'
      rw [heq] at hlo1 hhi1
      have hpos : 0 < 2 ^ j' := Nat.two_pow_pos j'
      have hlt1 : a * 2 ^ j' < (b + 1) * 2 ^ j' := lt_of_le_of_lt hlo1 hhi2
      have hlt2 : b * 2 ^ j' < (a + 1) * 2 ^ j' := lt_of_le_of_lt hlo2 hhi1
      have h1 : a < b + 1 := Nat.lt_of_mul_lt_mul_right hlt1
      have h2 : b < a + 1 := Nat.lt_of_mul_lt_mul_right hlt2
      omega
    have hsubX : (T j').image xMap ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c', hc', rfl⟩
      simp only [xMap, hc', ↓reduceDIte]
      exact hxOf_mem c' hc'
    have hsum1 : (T j').sum (fun c' => c' * 2 ^ j') ≤ X.sum (fun x => x.val) := by
      calc (T j').sum (fun c' => c' * 2 ^ j')
          ≤ (T j').sum (fun c' => (xMap c').val) := by
            refine Finset.sum_le_sum (fun c' hc' => ?_)
            simp only [xMap, hc', ↓reduceDIte]
            exact hxOf_lo c' hc'
        _ = ((T j').image xMap).sum (fun x => x.val) := (Finset.sum_image hxMap_inj).symm
        _ ≤ X.sum (fun x => x.val) := Finset.sum_le_sum_of_subset hsubX
    let T' := (T j').image (fun c' => c' - 1)
    have hT'inj : Set.InjOn (fun c' => c' - 1) (T j' : Set Nat) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha1 : 1 ≤ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
      have hb1 : 1 ≤ b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
      omega
    have hT'card : T'.card = (T j').card := Finset.card_image_of_injOn hT'inj
    have hT'sum : (T j').sum id = (T j').card + T'.sum id := by
      have h1 : T'.sum id = (T j').sum (fun c' => c' - 1) := Finset.sum_image hT'inj
      rw [h1]
      have h2 : (T j').sum id = (T j').sum (fun c' => 1 + (c' - 1)) :=
        Finset.sum_congr rfl (fun c' hc' => by dsimp only [id]; have := (Finset.mem_filter.mp hc').2.1; omega)
      rw [h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hTsum_ge : (T j').card + (Finset.range (T j').card).sum id ≤ (T j').sum id := by
      have hge := sum_id_ge_range T'
      rw [hT'card] at hge
      omega
    have htri := sum_range_tri (T j').card
    have hpow : 2 ^ j' = 2 * 2 ^ (j' - 1) := by
      have : j' = (j' - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
      ring
    have hmul : (T j').sum (fun c' => c' * 2 ^ j') = 2 ^ j' * (T j').sum id := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c' _ => Nat.mul_comm _ _)
    rw [hmul, hpow] at hsum1
    have hmul_le : 2 ^ (j' - 1) * (2 * ((T j').card + (Finset.range (T j').card).sum id)) ≤
        2 ^ (j' - 1) * (2 * (T j').sum id) := Nat.mul_le_mul_left _ (by omega)
    rw [htri] at hmul_le
    have hassoc1 : 2 ^ (j' - 1) * ((T j').card * ((T j').card + 1)) =
        2 ^ (j' - 1) * (T j').card * ((T j').card + 1) := by ring
    have hassoc2 : 2 ^ (j' - 1) * (2 * (T j').sum id) = 2 * 2 ^ (j' - 1) * (T j').sum id := by ring
    omega
  let g := (Finset.Ico 1 h).sum (fun j' => (T j').card)
  have hg_sq : g ^ 2 ≤ 16 * missSet.sum (fun j => d + 1 - dist i j) :=
    sum_t_sq_le _ h (fun j' => (T j').card) hT_bound
  have hsupp_eq : B'.supp w = targetSupp n i (A i) := by
    rw [hsupp]
    dsimp only
    have hall_filt : Finset.univ.filter (fun x : Fin (d + 1) => 0 * 2 ^ h ≤ x.val ∧ x.val < (0 + 1) * 2 ^ h) =
        Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, zero_add, one_mul,
        Nat.zero_le, iff_true]
      have := x.isLt; omega
    rw [hall_filt]
    ext l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, targetSupp]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx0 : x.val = 0
      · simp only [leaf, hx0, ↓reduceDIte]
        exact ⟨i, hself i, by simp⟩
      · by_cases hxX : x ∈ X
        · simp only [leaf, hx0, hxX, ↓reduceDIte]
          let y := (φ ⟨x, hxX⟩).1
          have hyE : y ∈ extraSet := (φ ⟨x, hxX⟩).2
          have hyOut : y ∈ out i := (Finset.mem_filter.mp hyE).1
          have hyne : y ≠ i := (Finset.mem_erase.mp hyOut).1
          have hyA : y ∈ A i := (Finset.mem_erase.mp hyOut).2
          exact ⟨y, hyA, by apply Fin.ext; simp [hyne, y]⟩
        · simp only [leaf, hx0, hxX, ↓reduceDIte]
          have hx1 : 1 ≤ x.val := by omega
          have hvA : vOf x ∈ A i := by
            by_contra hnot
            exact hxX (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hnot⟩)
          have hvne : vOf x ≠ i := hvOf_ne x hx1
          exact ⟨vOf x, hvA, by apply Fin.ext; simp [hvne]⟩
    · rintro ⟨j, hjA, rfl⟩
      by_cases hji : j = i
      · subst hji
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp [leaf]
      · have hjOut : j ∈ out i := Finset.mem_erase.mpr ⟨hji, hjA⟩
        by_cases hle : dist i j ≤ d
        · have hjKeep : j ∈ keepSet := Finset.mem_filter.mpr ⟨hjOut, hle⟩
          rw [← hkeep_img] at hjKeep
          rcases Finset.mem_image.mp hjKeep with ⟨x, hxF, hvx⟩
          have hx1 : 1 ≤ x.val := (Finset.mem_filter.mp hxF).2.1
          have hxA : vOf x ∈ A i := (Finset.mem_filter.mp hxF).2.2
          have hxnotX : x ∉ X := fun h => (Finset.mem_filter.mp h).2.2 hxA
          refine ⟨x, ?_⟩
          rw [hleaf_def x hx1 hxnotX]
          apply Fin.ext; dsimp only; rw [hvx]; simp [hji]
        · have hjExtra : j ∈ extraSet := Finset.mem_filter.mpr ⟨hjOut, by omega⟩
          let xsub := φ.symm ⟨j, hjExtra⟩
          have hxX : xsub.1 ∈ X := xsub.2
          have hx0 : xsub.1.val ≠ 0 := by
            have := (Finset.mem_filter.mp hxX).2.1; omega
          refine ⟨xsub.1, ?_⟩
          simp only [leaf, hx0, hxX, ↓reduceDIte]
          have hphi : (φ ⟨xsub.1, hxX⟩).1 = j := by
            have : φ ⟨xsub.1, hxX⟩ = ⟨j, hjExtra⟩ := φ.apply_symm_apply ⟨j, hjExtra⟩
            exact congrArg Subtype.val this
          apply Fin.ext; dsimp only; rw [hphi]; simp [hji]
  have hSz_fin : B'.gates.length ≤ Bcur.gates.length + 2 * h + g := by
    change B'.gates.length ≤ Bcur.gates.length + (Finset.Icc 1 h).sum (fun j' =>
      ((Active j').filter (fun c' => 0 * 2 ^ (h - j') ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - j'))).card) at hSz'
    dsimp only [g]
    omega
  refine ⟨B', w, g, hE', hSz_fin, hg_sq, hw, hsupp_eq⟩

private lemma compile_all_rows {n d h : Nat} (hn : n = 2 * d + 1) (hd : 1 ≤ d) (hdh : d + 1 ≤ 2 ^ h)
    (A : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ A i)
    (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : Fits n (fun _ => A))
    (rank : Fin n ≃ Fin n)
    (B : Built (2 * n) h)
    (I : ∀ j : Fin h, Fin n → Nat)
    (hI : ∀ j : Fin h, ∀ s : Fin n,
      I j s < 2 * n + B.gates.length ∧
      B.lvl (I j s) ≤ j.val ∧
      B.supp (I j s) = cycSupp (by omega : 0 < n) rank j.val s.val) :
    let dist := fun a b : Fin n => ((rank b).val + n - (rank a).val) % n
    let W := fun i : Fin n => (Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ A i)).sum (fun j => d + 1 - dist i j)
    ∀ t : Nat, t ≤ n →
      ∃ (B' : Built (2 * n) h) (Wout : ∀ i : Fin n, i.val < t → Nat) (g : Fin n → Nat),
        Extends B B' ∧
        B'.gates.length ≤ B.gates.length + t * (2 * h) + (Finset.univ.filter (fun i : Fin n => i.val < t)).sum g ∧
        (∀ i : Fin n, i.val < t → (g i) ^ 2 ≤ 16 * W i) ∧
        ∀ i (hi : i.val < t),
          Wout i hi < 2 * n + B'.gates.length ∧
          B'.supp (Wout i hi) = targetSupp n i (A i) := by
  intro dist W t
  induction t with
  | zero =>
      intro _
      refine ⟨B, fun _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ => 0,
        Extends.refl B, by simp, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
        fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨B1, W1, g1, hEB1, hSz1, hg1, hSp1⟩
      let i0 : Fin n := ⟨t, by omega⟩
      rcases compile_row hn hd hdh A hself hcard hfits rank B I hI B1 hEB1 i0 with
        ⟨B2, w0, g0, hE12, hSz2, hg0, hw0, hsupp0⟩
      let W2 : ∀ i : Fin n, i.val < t + 1 → Nat := fun i hi =>
        if hlt : i.val < t then W1 i hlt else w0
      let g2 : Fin n → Nat := fun i => if i = i0 then g0 else g1 i
      have hfilt_eq : Finset.univ.filter (fun i : Fin n => i.val < t + 1) =
          insert i0 (Finset.univ.filter (fun i : Fin n => i.val < t)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]
        omega
      have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin n => i.val < t) := by
        simp [i0]
      have hsum_g2 : (Finset.univ.filter (fun i : Fin n => i.val < t + 1)).sum g2 =
          g0 + (Finset.univ.filter (fun i : Fin n => i.val < t)).sum g1 := by
        rw [hfilt_eq, Finset.sum_insert hi0_not]
        simp only [g2, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : i ≠ i0 := by
          have hlt := (Finset.mem_filter.mp hi).2
          intro heq; subst heq; dsimp [i0] at hlt; omega
        simp only [hne, ↓reduceIte]
      refine ⟨B2, W2, g2, hEB1.trans hE12, ?_, ?_, ?_⟩
      · rw [hsum_g2]
        have : (t + 1) * (2 * h) = t * (2 * h) + 2 * h := by ring
        omega
      · intro i hi
        by_cases heq : i = i0
        · subst heq; simp only [g2, ↓reduceIte]; exact hg0
        · simp only [g2, heq, ↓reduceIte]
          have hlt : i.val < t := by
            have : i.val ≠ t := fun h => heq (Fin.ext h)
            omega
          exact hg1 i hlt
      · intro i hi
        by_cases hlt : i.val < t
        · simp only [W2, hlt, ↓reduceDIte]
          have h1 := hSp1 i hlt
          refine ⟨by have := hE12.1; omega, ?_⟩
          rw [(hE12.2 _ h1.1).2]; exact h1.2
        · simp only [W2, hlt, ↓reduceDIte]
          have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
          subst heq
          exact ⟨hw0, hsupp0⟩

private lemma main_theorem {n d h : Nat} (hn1 : 1 ≤ n) (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    (P A : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ A i)
    (hPsub : ∀ i, P i ⊆ A i)
    (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : Fits n (fun _ => A))
    (huniq : ∀ B : Fin n → Finset (Fin n),
      (∀ i, i ∈ B i ∧ P i ⊆ B i ∧ (B i).card ≤ d + 1) →
      Fits n (fun _ => B) →
      (∃ C, Makes n (fun _ => B) C ∧ Shallow n C h) → B = A)
    (e : Nat)
    (hcost : Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) ≤ (d + 1).choose 2 + e) :
    ∃ rank : Fin n ≃ Fin n,
      let miss := fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ A i)).card
      Finset.univ.sum (fun i : Fin n => (miss i) ^ 2) ≤ n * e ∧
      ∀ r : Nat, e ≤ r ^ 2 → ∃ C, Makes n (fun _ => A) C ∧ Shallow n C h ∧ C.size ≤ 4 * n * (h + r) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hn_eq : n = 1 := by omega
    refine ⟨Equiv.refl (Fin n), ?_, ?_⟩
    · have hzero : ∀ i : Fin n,
          ((Finset.univ : Finset (Fin n)).filter (fun j =>
            i ≠ j ∧ ((Equiv.refl (Fin n) j).val + n - (Equiv.refl (Fin n) i).val) % n ≤ 0 ∧ j ∉ A i)).card = 0 := by
        intro i
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h
        exact h.1 (Fin.ext (by omega))
      simp_rw [hzero]
      simp
    · intro r _
      let C : Circuit := { gates := [], output := 0 }
      refine ⟨C, ?_, ?_, ?_⟩
      · refine ⟨fun j hj => by simp [C] at hj, fun _ hg => by simp [C] at hg, fun _ i => ?_⟩
        refine ⟨2 * i.val + 1, by simp [C]; omega, fun l => ?_⟩
        have hAi : A i = {i} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hself i, fun j _ => Fin.ext (by omega)⟩
        dsimp only
        simp only [C, Circuit.wires, List.foldl_nil, unitVec_getD (2 * n) l (2 * i.val + 1) (by omega)]
        apply decide_eq_decide.mpr
        rw [hAi]
        simp only [Finset.mem_singleton, exists_eq_left, ↓reduceIte]
        constructor <;> intro h <;> exact h.symm
      · exact ⟨fun _ => 0, fun _ _ => rfl, fun j hj => by simp [C, Circuit.size] at hj⟩
      · simp [C, Circuit.size]
  · have hd1 : 1 ≤ d := by omega
    have hh1 : 1 ≤ h := by
      by_contra h0
      have heq : h = 0 := by omega
      rw [heq, Nat.pow_zero] at hdh
      omega
    have hacyc := free_acyclic hn hdh P A hself hPsub hcard hfits huniq
    rcases topo_rank (fun x y => y ∈ A x ∧ x ≠ y ∧ y ∉ P x) hacyc with ⟨rank, hfree⟩
    have hfree' : ∀ u v : Fin n, v ∈ A u → u ≠ v → v ∉ P u → (rank u).val < (rank v).val :=
      fun u v h1 h2 h3 => hfree u v ⟨h1, h2, h3⟩
    rcases distance_bounds hn P A hself hcard hfits rank hfree' e hcost with ⟨hmiss_sq, hW_sum⟩
    refine ⟨rank, hmiss_sq, fun r her => ?_⟩
    rcases buildIntervals (by omega : 0 < n) hh1 rank (h - 1) (by omega) with ⟨B0, I0, hLen0, hSp0⟩
    have hh_eq : h - 1 + 1 = h := by omega
    let I : ∀ j : Fin h, Fin n → Nat := fun j s => I0 ⟨j.val, by omega⟩ s
    have hI : ∀ j : Fin h, ∀ s : Fin n,
        I j s < 2 * n + B0.gates.length ∧
        B0.lvl (I j s) ≤ j.val ∧
        B0.supp (I j s) = cycSupp (by omega : 0 < n) rank j.val s.val := by
      intro j s
      exact hSp0 ⟨j.val, by omega⟩ s
    rcases compile_all_rows hn hd1 hdh A hself hcard hfits rank B0 I hI n (le_refl n) with
      ⟨Bf, Wout, g, _, hSzf, hgf, hSpf⟩
    have hfilt_univ : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
      ext i; simp
    rw [hfilt_univ] at hSzf
    have hsum_g_le : Finset.univ.sum g ≤ 4 * n * r := by
      have hsq : (Finset.univ.sum g) ^ 2 ≤ (4 * n * r) ^ 2 := by
        calc (Finset.univ.sum g) ^ 2
            ≤ n * Finset.univ.sum (fun i : Fin n => (g i) ^ 2) := cauchy_nat g
          _ ≤ n * Finset.univ.sum (fun i : Fin n =>
                16 * (Finset.univ.filter (fun j : Fin n =>
                  i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ A i)).sum
                  (fun j => d + 1 - ((rank j).val + n - (rank i).val) % n)) :=
              Nat.mul_le_mul_left n (Finset.sum_le_sum (fun i _ => hgf i i.isLt))
          _ = 16 * n * Finset.univ.sum (fun i : Fin n =>
                (Finset.univ.filter (fun j : Fin n =>
                  i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ A i)).sum
                  (fun j => d + 1 - ((rank j).val + n - (rank i).val) % n)) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ 16 * n * (n * e) := Nat.mul_le_mul_left (16 * n) hW_sum
          _ ≤ 16 * n * (n * r ^ 2) := Nat.mul_le_mul_left (16 * n) (Nat.mul_le_mul_left n her)
          _ = (4 * n * r) ^ 2 := by ring
      by_contra hgt
      have hlt : 4 * n * r < Finset.univ.sum g := by omega
      have hsq_lt : (4 * n * r) * (4 * n * r) < Finset.univ.sum g * Finset.univ.sum g :=
        Nat.mul_lt_mul'' hlt hlt
      rw [sq, sq] at hsq
      omega
    let C : Circuit := { gates := Bf.gates, output := 0 }
    refine ⟨C, ?_, ?_, ?_⟩
    · refine ⟨Bf.hRB, Bf.hOr2, fun _ i => ?_⟩
      have hi := hSpf i i.isLt
      refine ⟨Wout i i.isLt, hi.1, fun l => ?_⟩
      rw [Bf.hEval (Wout i i.isLt) hi.1 l, hi.2]
      simp only [targetSupp, Finset.mem_image]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
      · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩
    · exact ⟨Bf.lvl, Bf.hLvl0, fun j hj => ⟨Bf.hLvlLe j hj, Bf.hLvlG j hj⟩⟩
    · change Bf.gates.length ≤ 4 * n * (h + r)
      have hB0_le : B0.gates.length ≤ n * h := by
        rw [hLen0]
        calc (h - 1) * n ≤ h * n := Nat.mul_le_mul_right n (by omega)
          _ = n * h := Nat.mul_comm h n
      have h2nh : n * (2 * h) = 2 * (n * h) := by ring
      have h4nhr : 4 * n * (h + r) = 4 * (n * h) + 4 * n * r := by ring
      omega

end PEqualNP.Outside.L_lib_1932_aux

theorem PEqualNP.Outside.L_lib_1932 :
∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ d h : Nat, n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (P A : Fin n → Finset (Fin n)) =>
      (∀ i, i ∈ A i ∧ P i ⊆ A i ∧ (A i).card ≤ d+1) ∧ fits (fun _ => A) ∧
        ∃ C, makes (fun _ => A) C ∧ shallow C h
    let cost := fun (P : Fin n → Finset (Fin n)) => Finset.univ.sum (fun i => ((P i).erase i).card)
    ∀ P A, valid P A → (∀ B, valid P B → B = A) →
      ∀ e : Nat, cost P ≤ (d+1).choose 2 + e →
        ∃ rank : Fin n ≃ Fin n,
          let miss := fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
            i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ A i)).card
          Finset.univ.sum (fun i : Fin n => (miss i)^2) ≤ n*e ∧
          ∀ r : Nat, e ≤ r^2 → ∃ C, makes (fun _ => A) C ∧ shallow C h ∧ C.size ≤ 4*n*(h+r) := by
  intro n hn1 fits makes shallow d h hn hdh valid cost P A hval huniq e hcost
  exact PEqualNP.Outside.L_lib_1932_aux.main_theorem hn1 hn hdh P A
    (fun i => (hval.1 i).1)
    (fun i => (hval.1 i).2.1)
    (fun i => (hval.1 i).2.2)
    hval.2.1
    (fun B hB1 hB2 hB3 => huniq B ⟨hB1, hB2, hB3⟩)
    e hcost
