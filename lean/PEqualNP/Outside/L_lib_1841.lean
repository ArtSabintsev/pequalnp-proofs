import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1841_aux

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

private lemma wires_prefix_getD (gs : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length) :
    (({ gates := gs, output := 0 } : Circuit).wires x).getD w false = x.getD w false := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
      rw [wires_append_gate, list_getD_append_lt]
      · exact ih
      · rw [wires_length]; omega

private lemma wires_take_getD (gs1 gs2 : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length + gs1.length) :
    (({ gates := gs1 ++ gs2, output := 0 } : Circuit).wires x).getD w false =
    (({ gates := gs1, output := 0 } : Circuit).wires x).getD w false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
      rw [← List.append_assoc, wires_append_gate, list_getD_append_lt]
      · exact ih
      · rw [wires_length, Circuit.size, List.length_append]; omega

private lemma wires_gate_eval (C : Circuit) (x : List Bool) (j : Nat) (hj : j < C.size) :
    (C.wires x).getD (x.length + j) false =
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (({ gates := C.gates.take j, output := 0 } : Circuit).wires x).getD i false) := by
  have hj' : j < C.gates.length := hj
  have hsplit : C.gates = (C.gates.take j ++ [C.gates[j]'hj']) ++ C.gates.drop (j + 1) := by
    have h1 : C.gates.take (j + 1) = C.gates.take j ++ [C.gates[j]'hj'] := List.take_succ_eq_append_getElem hj'
    rw [← h1, List.take_append_drop]
  have hlen1 : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj')
  have hlen2 : (C.gates.take j ++ [C.gates[j]'hj']).length = j + 1 := by
    rw [List.length_append, hlen1, List.length_singleton]
  have hgate : gateAt C j = C.gates[j]'hj' := by
    simp only [gateAt, List.getD, List.getElem?_eq_getElem hj', Option.getD_some]
  have hCeq : C.wires x = ({ gates := C.gates, output := 0 } : Circuit).wires x := rfl
  rw [hCeq]
  conv_lhs => rw [hsplit]
  rw [wires_take_getD (C.gates.take j ++ [C.gates[j]'hj']) (C.gates.drop (j + 1)) x (x.length + j) (by omega)]
  rw [wires_append_gate, list_getD_append_ge]
  · rw [wires_length, Circuit.size, hlen1, Nat.sub_self, hgate]
    rfl
  · rw [wires_length, Circuit.size, hlen1]

private lemma wires_gate_or2 (C : Circuit) (x : List Bool) (j u v : Nat)
    (hj : j < C.size)
    (hRB : ReadsBack x.length C)
    (hop : (gateAt C j).op = GateOp.or)
    (hinp : (gateAt C j).inputs = [u, v]) :
    (C.wires x).getD (x.length + j) false =
    ((C.wires x).getD u false || (C.wires x).getD v false) := by
  have hu : u < x.length + j := hRB j hj u (by rw [hinp]; simp)
  have hv : v < x.length + j := hRB j hj v (by rw [hinp]; simp)
  have hlen : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  have hget : ∀ w < x.length + j,
      (({ gates := C.gates.take j, output := 0 } : Circuit).wires x).getD w false =
      (C.wires x).getD w false := by
    intro w hw
    have hCeq : C.wires x = ({ gates := C.gates.take j ++ C.gates.drop j, output := 0 } : Circuit).wires x := by
      simp only [Circuit.wires, ← hsplit]
    rw [hCeq, wires_take_getD]
    omega
  rw [wires_gate_eval C x j hj, hop, hinp]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
  rw [hget u hu, hget v hv]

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

private noncomputable def wireSupp (m : Nat) (C : Circuit) (w : Nat) : Finset (Fin m) :=
  Finset.univ.filter (fun l : Fin m => (C.wires (unitVec m l)).getD w false = true)

private lemma wireSupp_input (m : Nat) (C : Circuit) (w : Nat) (hw : w < m) :
    wireSupp m C w = {⟨w, hw⟩} := by
  ext l
  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have h1 : (C.wires (unitVec m l)).getD w false = (unitVec m l).getD w false := by
    exact wires_prefix_getD C.gates (unitVec m l) w (by rw [unitVec_length]; exact hw)
  rw [h1, unitVec_getD m l w hw, decide_eq_true_eq]
  constructor
  · intro h; exact Fin.ext h.symm
  · intro h; rw [h]

private lemma gate_or2_inputs (m : Nat) (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : Nat) (hj : j < C.size) :
    ∃ u v : Nat, (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs = [u, v] ∧
      u < m + j ∧ v < m + j := by
  have hmem : gateAt C j ∈ C.gates := by
    have hgate : gateAt C j = C.gates[j] := by
      simp only [gateAt, List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgate]
    exact List.getElem_mem hj
  rcases hOr2 (gateAt C j) hmem with ⟨hop, hlen⟩
  rcases List.length_eq_two.mp hlen with ⟨u, v, huv⟩
  refine ⟨u, v, hop, huv, hRB j hj u (by rw [huv]; simp), hRB j hj v (by rw [huv]; simp)⟩

private lemma wireSupp_gate (m : Nat) (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : Nat) (hj : j < C.size) :
    ∃ u v : Nat, (gateAt C j).inputs = [u, v] ∧ u < m + j ∧ v < m + j ∧
      wireSupp m C (m + j) = wireSupp m C u ∪ wireSupp m C v := by
  rcases gate_or2_inputs m C hRB hOr2 j hj with ⟨u, v, hop, huv, hu, hv⟩
  refine ⟨u, v, huv, hu, hv, ?_⟩
  ext l
  simp only [wireSupp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlen : (unitVec m l).length = m := unitVec_length m l
  have hev := wires_gate_or2 C (unitVec m l) j u v hj (by rwa [hlen]) hop huv
  rw [hlen] at hev
  rw [hev, Bool.or_eq_true]

private lemma card_wireSupp_le_pow_level {m : Nat} (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hL0 : ∀ w < m, level w = 0)
    (hLG : ∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (m + j)) :
    ∀ w < m + C.size, (wireSupp m C w).card ≤ 2 ^ (level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      by_cases hwm : w < m
      · rw [wireSupp_input m C w hwm, Finset.card_singleton, hL0 w hwm]
        norm_num
      · let j := w - m
        have hj : j < C.size := by omega
        have hwj : m + j = w := by omega
        rcases wireSupp_gate m C hRB hOr2 j hj with ⟨u, v, huv, hu, hv, hsupp⟩
        rw [← hwj, hsupp]
        have hlu : level u < level (m + j) := hLG j hj u (by rw [huv]; simp)
        have hlv : level v < level (m + j) := hLG j hj v (by rw [huv]; simp)
        have hcu : (wireSupp m C u).card ≤ 2 ^ (level u) := ih u (by omega) (by omega)
        have hcv : (wireSupp m C v).card ≤ 2 ^ (level v) := ih v (by omega) (by omega)
        have hpu : 2 ^ (level u) ≤ 2 ^ (level (m + j) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpv : 2 ^ (level v) ≤ 2 ^ (level (m + j) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ (level (m + j) - 1) + 2 ^ (level (m + j) - 1) = 2 ^ (level (m + j)) := by
          have hpos : 1 ≤ level (m + j) := by omega
          have heq : level (m + j) = (level (m + j) - 1) + 1 := by omega
          conv_rhs => rw [heq, Nat.pow_succ]
          omega
        calc (wireSupp m C u ∪ wireSupp m C v).card
            ≤ (wireSupp m C u).card + (wireSupp m C v).card := Finset.card_union_le _ _
          _ ≤ 2 ^ (level (m + j) - 1) + 2 ^ (level (m + j) - 1) := by omega
          _ = 2 ^ (level (m + j)) := hpow

private lemma pow_sub_step (Lu L tu t : Nat)
    (hLu : Lu + 1 ≤ L) (htu : tu ≤ Lu) (ht : tu + 1 ≤ t) (htL : t ≤ L) :
    2 ^ Lu + 2 ^ (L - t) ≤ 2 ^ (L - 1) + 2 ^ (Lu - tu) := by
  have h1 : 2 ^ Lu = 2 ^ (Lu - tu) * 2 ^ tu := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2 ^ (L - 1) = 2 ^ (L - 1 - tu) * 2 ^ tu := by
    rw [← Nat.pow_add]; congr 1; omega
  have hle1 : 2 ^ (Lu - tu) ≤ 2 ^ (L - 1 - tu) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : 2 ^ (L - t) ≤ 2 ^ (L - 1 - tu) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_pos : 1 ≤ 2 ^ tu := Nat.one_le_two_pow
  have hdiff : 2 ^ (Lu - tu) * (2 ^ tu - 1) ≤ 2 ^ (L - 1 - tu) * (2 ^ tu - 1) :=
    Nat.mul_le_mul_right _ hle1
  have hmul1 : 2 ^ (Lu - tu) * (2 ^ tu - 1) + 2 ^ (Lu - tu) = 2 ^ Lu := by
    rw [h1]
    have : 2 ^ tu = (2 ^ tu - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
  have hmul2 : 2 ^ (L - 1 - tu) * (2 ^ tu - 1) + 2 ^ (L - 1 - tu) = 2 ^ (L - 1) := by
    rw [h2]
    have : 2 ^ tu = (2 ^ tu - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
  omega

private lemma pow_sub_lift (L h t t' : Nat)
    (hLh : L ≤ h) (htL : t ≤ L) (htt' : t ≤ t') (ht'h : t' ≤ h) :
    2 ^ L + 2 ^ (h - t') ≤ 2 ^ h + 2 ^ (L - t) := by
  have h1 : 2 ^ L = 2 ^ (L - t) * 2 ^ t := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2 ^ h = 2 ^ (h - t) * 2 ^ t := by
    rw [← Nat.pow_add]; congr 1; omega
  have hle1 : 2 ^ (L - t) ≤ 2 ^ (h - t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : 2 ^ (h - t') ≤ 2 ^ (h - t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hdiff : 2 ^ (L - t) * (2 ^ t - 1) ≤ 2 ^ (h - t) * (2 ^ t - 1) :=
    Nat.mul_le_mul_right _ hle1
  have hmul1 : 2 ^ (L - t) * (2 ^ t - 1) + 2 ^ (L - t) = 2 ^ L := by
    rw [h1]
    have : 2 ^ t = (2 ^ t - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
  have hmul2 : 2 ^ (h - t) * (2 ^ t - 1) + 2 ^ (h - t) = 2 ^ h := by
    rw [h2]
    have : 2 ^ t = (2 ^ t - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
  omega

private lemma spare_leaf_bound_aux {m : Nat} (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hL0 : ∀ w < m, level w = 0)
    (hLG : ∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (m + j))
    (p : Fin m) :
    ∀ w < m + C.size, p ∈ wireSupp m C w →
      let D := (Finset.range C.size).filter (fun j =>
        m + j ≤ w ∧ p ∈ wireSupp m C (m + j) ∧ wireSupp m C (m + j) ⊆ wireSupp m C w)
      (wireSupp m C w).card + 2 ^ (level w - min D.card (level w)) ≤ 2 ^ (level w) + 1 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw hp D
      by_cases hwm : w < m
      · rw [wireSupp_input m C w hwm, Finset.card_singleton, hL0 w hwm]
        norm_num
      · let j := w - m
        have hj : j < C.size := by omega
        have hwj : m + j = w := by omega
        rcases wireSupp_gate m C hRB hOr2 j hj with ⟨u, v, huv, hu, hv, hsupp⟩
        have hpuv : p ∈ wireSupp m C u ∨ p ∈ wireSupp m C v := by
          rw [← hwj, hsupp, Finset.mem_union] at hp
          exact hp
        have hstep : ∀ a b : Nat, a < w → b < w →
            wireSupp m C w = wireSupp m C a ∪ wireSupp m C b →
            level a < level w → level b < level w → p ∈ wireSupp m C a →
            (wireSupp m C w).card + 2 ^ (level w - min D.card (level w)) ≤ 2 ^ (level w) + 1 := by
          intro a b ha hb hsw hla hlb hpa
          let Da := (Finset.range C.size).filter (fun k =>
            m + k ≤ a ∧ p ∈ wireSupp m C (m + k) ∧ wireSupp m C (m + k) ⊆ wireSupp m C a)
          have hDa_sub : Da ⊆ D.erase j := by
            intro k hk
            simp only [Da, D, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk ⊢
            refine ⟨by omega, hk.1, by omega, hk.2.2.1, ?_⟩
            intro x hx
            rw [hsw, Finset.mem_union]
            left
            exact hk.2.2.2 hx
          have hjD : j ∈ D := by
            simp only [D, Finset.mem_filter, Finset.mem_range, hwj]
            exact ⟨hj, le_refl w, hp, Finset.Subset.refl _⟩
          have hDa_lt : Da.card + 1 ≤ D.card := by
            have hle := Finset.card_le_card hDa_sub
            rw [Finset.card_erase_of_mem hjD] at hle
            have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨j, hjD⟩
            omega
          have hiha := ih a ha (by omega) hpa
          change (wireSupp m C a).card + 2 ^ (level a - min Da.card (level a)) ≤ 2 ^ (level a) + 1 at hiha
          have hcb : (wireSupp m C b).card ≤ 2 ^ (level b) :=
            card_wireSupp_le_pow_level C hRB hOr2 level hL0 hLG b (by omega)
          have hpb : 2 ^ (level b) ≤ 2 ^ (level w - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have htu_le : min Da.card (level a) ≤ level a := Nat.min_le_right _ _
          have htu_step : min Da.card (level a) + 1 ≤ min D.card (level w) := by omega
          have hps := pow_sub_step (level a) (level w) (min Da.card (level a))
            (min D.card (level w)) (by omega) htu_le htu_step (Nat.min_le_right _ _)
          have hpow : 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w) := by
            have heq : level w = (level w - 1) + 1 := by omega
            conv_rhs => rw [heq, Nat.pow_succ]
            omega
          have hun : (wireSupp m C w).card ≤ (wireSupp m C a).card + (wireSupp m C b).card := by
            rw [hsw]; exact Finset.card_union_le _ _
          omega
        have hlu : level u < level w := by rw [← hwj]; exact hLG j hj u (by rw [huv]; simp)
        have hlv : level v < level w := by rw [← hwj]; exact hLG j hj v (by rw [huv]; simp)
        rcases hpuv with hpu | hpv
        · exact hstep u v (by omega) (by omega) (by rw [← hwj]; exact hsupp) hlu hlv hpu
        · exact hstep v u (by omega) (by omega) (by rw [← hwj, hsupp, Finset.union_comm]) hlv hlu hpv

private lemma spare_leaf_bound {m : Nat} (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat) (h : Nat)
    (hL0 : ∀ w < m, level w = 0)
    (hLG : ∀ j < C.size, level (m + j) ≤ h ∧ ∀ w ∈ (gateAt C j).inputs, level w < level (m + j))
    (p : Fin m) (w : Nat) (hw : w < m + C.size) (hp : p ∈ wireSupp m C w)
    (G : Finset Nat)
    (hG : ∀ j < C.size, p ∈ wireSupp m C (m + j) → wireSupp m C (m + j) ⊆ wireSupp m C w → j ∈ G) :
    (wireSupp m C w).card + 2 ^ (h - min G.card h) ≤ 2 ^ h + 1 := by
  have haux := spare_leaf_bound_aux C hRB hOr2 level hL0 (fun j hj => (hLG j hj).2) p w hw hp
  dsimp only at haux
  let D := (Finset.range C.size).filter (fun j =>
    m + j ≤ w ∧ p ∈ wireSupp m C (m + j) ∧ wireSupp m C (m + j) ⊆ wireSupp m C w)
  have hDG : D ⊆ G := by
    intro j hj
    simp only [D, Finset.mem_filter, Finset.mem_range] at hj
    exact hG j hj.1 hj.2.2.1 hj.2.2.2
  have hcard : D.card ≤ G.card := Finset.card_le_card hDG
  have hLw : level w ≤ h := by
    by_cases hwm : w < m
    · rw [hL0 w hwm]; omega
    · have hj : w - m < C.size := by omega
      have heq : m + (w - m) = w := by omega
      rw [← heq]
      exact (hLG (w - m) hj).1
  have hlift := pow_sub_lift (level w) h (min D.card (level w)) (min G.card h)
    hLw (Nat.min_le_right _ _) (by omega) (Nat.min_le_right _ _)
  change (wireSupp m C w).card + 2 ^ (level w - min D.card (level w)) ≤ 2 ^ (level w) + 1 at haux
  omega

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

private lemma pos_mem_targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) :
    (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ targetSupp n i S ↔ i ∈ S := by
  simp only [targetSupp, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, heq⟩
    have hv := congrArg Fin.val heq
    dsimp only at hv
    by_cases hji : j = i
    · rwa [← hji]
    · simp only [hji, ↓reduceIte] at hv; omega
  · intro hi
    exact ⟨i, hi, by simp⟩

private lemma other_pos_notMem_targetSupp (n : Nat) (i i' : Fin n) (hne : i' ≠ i)
    (S : Finset (Fin n)) :
    (⟨2 * i'.val + 1, by omega⟩ : Fin (2 * n)) ∉ targetSupp n i S := by
  simp only [targetSupp, Finset.mem_image]
  rintro ⟨j, _, heq⟩
  have hv := congrArg Fin.val heq
  dsimp only at hv
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte] at hv
    exact hne (Fin.ext (by omega))
  · simp only [hji, ↓reduceIte] at hv
    omega

private lemma neg_mem_targetSupp (n : Nat) (i j : Fin n) (hne : j ≠ i) (S : Finset (Fin n)) :
    (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ targetSupp n i S ↔ j ∈ S := by
  simp only [targetSupp, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, heq⟩
    have hv := congrArg Fin.val heq
    dsimp only at hv
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte] at hv; omega
    · simp only [hki, ↓reduceIte] at hv
      have : k = j := Fin.ext (by omega)
      rwa [← this]
  · intro hj
    refine ⟨j, hj, ?_⟩
    apply Fin.ext
    simp only [hne, ↓reduceIte, Nat.add_zero]

private lemma wireSupp_eq_targetSupp {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hmakes : Makes n M C) (b : Bool) (i : Fin n) :
    ∃ w < 2 * n + C.size, wireSupp (2 * n) C w = targetSupp n i (M b i) := by
  rcases hmakes.2.2 b i with ⟨w, hw, hev⟩
  refine ⟨w, hw, ?_⟩
  ext l
  simp only [wireSupp, targetSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [hev l, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hlv⟩
    exact ⟨j, hj, Fin.ext hlv.symm⟩
  · rintro ⟨j, hj, hlj⟩
    exact ⟨j, hj, by rw [← hlj]⟩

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

private lemma fits_flip {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (hf : Fits n M) :
    Fits n (fun b => M (!b)) := by
  intro i z hne
  have h := (fits_iff_or M z i hne.symm).mp (hf z i hne.symm)
  rw [fits_iff_or (fun b => M (!b)) i z hne]
  simp only [Bool.not_false, Bool.not_true]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨h2, h1⟩
  · left; exact ⟨h2, h1⟩

private lemma makes_flip {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hm : Makes n M C) : Makes n (fun b => M (!b)) C := by
  refine ⟨hm.1, hm.2.1, fun b i => hm.2.2 (!b) i⟩

private lemma sum_offdiag_ge {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (hf : Fits n M) :
    n * (n - 1) ≤
      (∑ i : Fin n, (M false i \ {i}).card) + (∑ i : Fin n, (M true i \ {i}).card) := by
  have hpair : ∀ i : Fin n, ∀ z ∈ Finset.univ.erase i,
      1 ≤ (if z ∈ M false i then 1 else 0) + (if i ∈ M true z then 1 else 0) := by
    intro i z hz
    have hne : i ≠ z := (Finset.mem_erase.mp hz).1.symm
    rcases (fits_iff_or M i z hne).mp (hf i z hne) with ⟨_, h2⟩ | ⟨h1, _⟩
    · simp [h2]
    · simp [h1]
  have hsum1 : ∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, 1 = n * (n - 1) := by
    have heach : ∀ i : Fin n, ∑ z ∈ Finset.univ.erase i, (1 : Nat) = n - 1 := by
      intro i
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun i _ => heach i), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
  have hsum_le : n * (n - 1) ≤
      (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, if z ∈ M false i then 1 else 0) +
      (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, if i ∈ M true z then 1 else 0) := by
    rw [← hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun z hz => hpair i z hz)
  have hfalse : (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, if z ∈ M false i then 1 else 0) =
      ∑ i : Fin n, (M false i \ {i}).card := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.card_filter]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_sdiff, Finset.mem_singleton]
    tauto
  have htrue : (∑ i : Fin n, ∑ z ∈ Finset.univ.erase i, if i ∈ M true z then 1 else 0) =
      ∑ z : Fin n, (M true z \ {z}).card := by
    have hsw1 : ∀ i : Fin n,
        (∑ z ∈ Finset.univ.erase i, if i ∈ M true z then 1 else 0) =
        ∑ z : Fin n, if z ≠ i ∧ i ∈ M true z then 1 else 0 := by
      intro i
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.erase i).filter (fun z : Fin n => i ∈ M true z) =
          Finset.univ.filter (fun z : Fin n => z ≠ i ∧ i ∈ M true z) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [hfilt, Finset.sum_filter]
    have hsw2 : (∑ i : Fin n, ∑ z : Fin n, if z ≠ i ∧ i ∈ M true z then 1 else 0) =
        ∑ z : Fin n, ∑ i : Fin n, if z ≠ i ∧ i ∈ M true z then 1 else 0 := Finset.sum_comm
    rw [Finset.sum_congr rfl (fun i _ => hsw1 i), hsw2]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.card_filter]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, ne_comm]
    tauto
  omega

private lemma pow_tangent (r s : Nat) : 2 ^ r * (s + 1) ≤ 2 ^ s + 2 ^ r * r := by
  by_cases h : s ≤ r
  · by_cases hlt : s < r
    · have hle : s + 1 ≤ r := by omega
      have hm : 2 ^ r * (s + 1) ≤ 2 ^ r * r := Nat.mul_le_mul_left _ hle
      exact le_trans hm (Nat.le_add_left _ _)
    · have heq : s = r := by omega
      subst heq
      have : 2 ^ s * (s + 1) = 2 ^ s + 2 ^ s * s := by ring
      omega
  · let k := s - r
    have hs : s = r + k := by omega
    have hkl : k + 1 ≤ 2 ^ k := by
      induction k with
      | zero => norm_num
      | succ m ih =>
          rw [Nat.pow_succ]
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
    rw [hs, Nat.pow_add]
    have h1 : 2 ^ r * (r + k + 1) = 2 ^ r * (k + 1) + 2 ^ r * r := by ring
    have h2 : 2 ^ r * (k + 1) ≤ 2 ^ r * 2 ^ k := Nat.mul_le_mul_left _ hkl
    omega

private lemma lower_bound_all_self {n h r : Nat} (hr : r ≤ h)
    (hgap : 2 ^ (h + 1) - n < 2 ^ (r + 1)) (hn_lt : n < 2 ^ (h + 1))
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hf : Fits n M) (hm : Makes n M C) (hs : Shallow n C h)
    (hself : ∀ i : Fin n, i ∈ M false i ∧ i ∈ M true i) :
    n * (h - r) ≤ C.size := by
  rcases hs with ⟨level, hL0, hLG⟩
  let G : Fin n → Finset Nat := fun i =>
    (Finset.range C.size).filter (fun j =>
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C (2 * n + j) ∧
      ∀ i' : Fin n, i' ≠ i →
        (⟨2 * i'.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp (2 * n) C (2 * n + j))
  have hG_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) G := by
    intro i1 _ i2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [G, Finset.mem_filter, Finset.mem_range] at hj1 hj2
    exact hj1.2.2 i2 hne.symm hj2.2.1
  have hG_sum : ∑ i : Fin n, (G i).card ≤ C.size := by
    have hun : (Finset.univ.biUnion G).card = ∑ i : Fin n, (G i).card :=
      Finset.card_biUnion (fun i1 _ i2 _ hne => hG_disj (by simp) (by simp) hne)
    rw [← hun]
    have hsub : Finset.univ.biUnion G ⊆ Finset.range C.size := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨i, _, hji⟩
      exact (Finset.mem_filter.mp hji).1
    calc (Finset.univ.biUnion G).card ≤ (Finset.range C.size).card := Finset.card_le_card hsub
      _ = C.size := Finset.card_range C.size
  let t : Fin n → Nat := fun i => min (G i).card h
  let s : Fin n → Nat := fun i => h - t i
  have hoff_bound : ∀ b : Bool, ∀ i : Fin n,
      (M b i \ {i}).card + 2 ^ (s i) ≤ 2 ^ h := by
    intro b i
    rcases wireSupp_eq_targetSupp M C hm b i with ⟨w, hw, hws⟩
    have hi_in : i ∈ M b i := by cases b; exact (hself i).1; exact (hself i).2
    have hp_in : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C w := by
      rw [hws, pos_mem_targetSupp]; exact hi_in
    have hGmem : ∀ j < C.size,
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C (2 * n + j) →
        wireSupp (2 * n) C (2 * n + j) ⊆ wireSupp (2 * n) C w → j ∈ G i := by
      intro j hj hpj hsub
      simp only [G, Finset.mem_filter, Finset.mem_range]
      refine ⟨hj, hpj, fun i' hne hpi' => ?_⟩
      have hm' := hsub hpi'
      rw [hws] at hm'
      exact other_pos_notMem_targetSupp n i i' hne (M b i) hm'
    have hsb := spare_leaf_bound C hm.1 hm.2.1 level h hL0 hLG
      ⟨2 * i.val + 1, by omega⟩ w hw hp_in (G i) hGmem
    rw [hws, card_targetSupp] at hsb
    have hcard_sdiff : (M b i \ {i}).card + 1 = (M b i).card := by
      have heq : M b i \ {i} = (M b i).erase i := by ext x; simp [and_comm]
      rw [heq, Finset.card_erase_of_mem hi_in]
      have hpos : 1 ≤ (M b i).card := Finset.card_pos.mpr ⟨i, hi_in⟩
      omega
    change (M b i).card + 2 ^ (s i) ≤ 2 ^ h + 1 at hsb
    omega
  have hsum_off := sum_offdiag_ge M hf
  have hsum_ub :
      (∑ i : Fin n, (M false i \ {i}).card) + (∑ i : Fin n, (M true i \ {i}).card) +
      2 * (∑ i : Fin n, 2 ^ (s i)) ≤ n * 2 ^ (h + 1) := by
    have h1 : (∑ i : Fin n, (M false i \ {i}).card) + (∑ i : Fin n, 2 ^ (s i)) ≤
        ∑ i : Fin n, 2 ^ h := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => hoff_bound false i)
    have h2 : (∑ i : Fin n, (M true i \ {i}).card) + (∑ i : Fin n, 2 ^ (s i)) ≤
        ∑ i : Fin n, 2 ^ h := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => hoff_bound true i)
    have hconst : ∑ _i : Fin n, 2 ^ h = n * 2 ^ h := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [hconst] at h1 h2
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; ring
    rw [hpow]
    have : n * (2 * 2 ^ h) = n * 2 ^ h + n * 2 ^ h := by ring
    omega
  have hsum_pow : ∑ i : Fin n, 2 ^ (s i) ≤ n * 2 ^ r := by
    have hle1 : 2 * (∑ i : Fin n, 2 ^ (s i)) ≤ n * (2 ^ (h + 1) - n + 1) := by
      have hmn : n * (n - 1) + n * (2 ^ (h + 1) - n + 1) = n * 2 ^ (h + 1) := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · rw [← Nat.mul_add]
          congr 1; omega
      omega
    have hgap2 : 2 ^ (h + 1) - n + 1 ≤ 2 * 2 ^ r := by
      rw [Nat.pow_succ] at hgap; omega
    have hle2 : n * (2 ^ (h + 1) - n + 1) ≤ n * (2 * 2 ^ r) := Nat.mul_le_mul_left n hgap2
    have : n * (2 * 2 ^ r) = 2 * (n * 2 ^ r) := by ring
    omega
  have hsum_tan : 2 ^ r * ((∑ i : Fin n, s i) + n) ≤
      (∑ i : Fin n, 2 ^ (s i)) + 2 ^ r * (n * r) := by
    have h1 : ∑ i : Fin n, 2 ^ r * (s i + 1) ≤ ∑ i : Fin n, (2 ^ (s i) + 2 ^ r * r) :=
      Finset.sum_le_sum (fun i _ => pow_tangent r (s i))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hc1 : ∑ _i : Fin n, (1 : Nat) = n := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    have hc2 : ∑ _i : Fin n, 2 ^ r * r = 2 ^ r * (n * r) := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
    rw [hc1, hc2] at h1
    exact h1
  have hsum_s : ∑ i : Fin n, s i ≤ n * r := by
    have hle : 2 ^ r * ((∑ i : Fin n, s i) + n) ≤ 2 ^ r * (n * r + n) := by
      have : n * 2 ^ r + 2 ^ r * (n * r) = 2 ^ r * (n * r + n) := by ring
      omega
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hle2 := Nat.le_of_mul_le_mul_left hle hpos
    omega
  have hts : (∑ i : Fin n, t i) + (∑ i : Fin n, s i) = n * h := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ i : Fin n, t i + s i = h := by
      intro i
      have : t i ≤ h := Nat.min_le_right _ _
      dsimp [s]; omega
    rw [Finset.sum_congr rfl (fun i _ => heach i), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
  have ht_le_G : ∑ i : Fin n, t i ≤ ∑ i : Fin n, (G i).card :=
    Finset.sum_le_sum (fun i _ => Nat.min_le_left _ _)
  have hnr : n * (h - r) + n * r = n * h := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

private noncomputable def reachGates (m : Nat) (C : Circuit) (hRB : ReadsBack m C) :
    Nat → Finset Nat
  | w =>
      if hw : m ≤ w ∧ w - m < C.size then
        let j := w - m
        insert j (((gateAt C j).inputs).attach.foldr
          (fun ⟨u, hu⟩ acc =>
            have hlt : u < w := by
              have h1 := hRB j hw.2 u hu
              omega
            reachGates m C hRB u ∪ acc) ∅)
      else ∅
termination_by w => w

private lemma reachGates_lt (m : Nat) (C : Circuit) (hRB : ReadsBack m C)
    (w : Nat) (hw : w < m) : reachGates m C hRB w = ∅ := by
  rw [reachGates]
  have hnot : ¬ (m ≤ w ∧ w - m < C.size) := by omega
  simp only [hnot, ↓reduceDIte]

private lemma reachGates_gate (m : Nat) (C : Circuit) (hRB : ReadsBack m C)
    (j u v : Nat) (hj : j < C.size) (huv : (gateAt C j).inputs = [u, v]) :
    reachGates m C hRB (m + j) = insert j (reachGates m C hRB u ∪ reachGates m C hRB v) := by
  conv_lhs => rw [reachGates]
  have hw : m ≤ m + j ∧ m + j - m < C.size := ⟨by omega, by omega⟩
  rw [dif_pos hw]
  dsimp only
  have hfold : ∀ (l : List Nat),
      l.attach.foldr (fun x acc => reachGates m C hRB x.1 ∪ acc) ∅ =
      l.foldr (fun a acc => reachGates m C hRB a ∪ acc) ∅ := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        simp only [List.attach_cons, List.foldr_cons]
        congr 1
        rw [List.foldr_map]
        exact ih
  rw [hfold (gateAt C (m + j - m)).inputs, Nat.add_sub_cancel_left, huv]
  simp

private lemma reachGates_props {m : Nat} (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ w < m + C.size,
      (∀ j ∈ reachGates m C hRB w, j < C.size ∧ wireSupp m C (m + j) ⊆ wireSupp m C w) ∧
      (m ≤ w → ∀ l ∈ wireSupp m C w, ∃ j ∈ reachGates m C hRB w, l.val ∈ (gateAt C j).inputs) ∧
      (∀ j ∈ reachGates m C hRB w, m + j ≠ w →
        ∃ k ∈ reachGates m C hRB w, m + j ∈ (gateAt C k).inputs) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      by_cases hwm : w < m
      · rw [reachGates_lt m C hRB w hwm]
        refine ⟨fun j hj => absurd hj (Finset.notMem_empty j), fun hge => by omega,
          fun j hj => absurd hj (Finset.notMem_empty j)⟩
      · let j0 := w - m
        have hj0 : j0 < C.size := by omega
        have hwj0 : m + j0 = w := by omega
        rcases wireSupp_gate m C hRB hOr2 j0 hj0 with ⟨u, v, huv, hu, hv, hsupp⟩
        have hreach : reachGates m C hRB w = insert j0 (reachGates m C hRB u ∪ reachGates m C hRB v) := by
          rw [← hwj0]; exact reachGates_gate m C hRB j0 u v hj0 huv
        have ihu := ih u (by omega) (by omega)
        have ihv := ih v (by omega) (by omega)
        have hj0_mem : j0 ∈ reachGates m C hRB w := by rw [hreach]; exact Finset.mem_insert_self _ _
        have hu_sub : reachGates m C hRB u ⊆ reachGates m C hRB w := by
          intro k hk; rw [hreach]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hk)
        have hv_sub : reachGates m C hRB v ⊆ reachGates m C hRB w := by
          intro k hk; rw [hreach]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hk)
        have hsupp_w : wireSupp m C w = wireSupp m C u ∪ wireSupp m C v := by
          rw [← hwj0]; exact hsupp
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          rw [hreach, Finset.mem_insert, Finset.mem_union] at hj
          rcases hj with rfl | hju | hjv
          · exact ⟨hj0, by rw [hwj0]⟩
          · rcases ihu.1 j hju with ⟨hjc, hjs⟩
            exact ⟨hjc, fun x hx => by rw [hsupp_w]; exact Finset.mem_union_left _ (hjs hx)⟩
          · rcases ihv.1 j hjv with ⟨hjc, hjs⟩
            exact ⟨hjc, fun x hx => by rw [hsupp_w]; exact Finset.mem_union_right _ (hjs hx)⟩
        · intro _ l hl
          rw [hsupp_w, Finset.mem_union] at hl
          rcases hl with hlu | hlv
          · by_cases hum : u < m
            · rw [wireSupp_input m C u hum, Finset.mem_singleton] at hlu
              exact ⟨j0, hj0_mem, by rw [huv, hlu]; simp⟩
            · rcases ihu.2.1 (by omega) l hlu with ⟨k, hk, hlk⟩
              exact ⟨k, hu_sub hk, hlk⟩
          · by_cases hvm : v < m
            · rw [wireSupp_input m C v hvm, Finset.mem_singleton] at hlv
              exact ⟨j0, hj0_mem, by rw [huv, hlv]; simp⟩
            · rcases ihv.2.1 (by omega) l hlv with ⟨k, hk, hlk⟩
              exact ⟨k, hv_sub hk, hlk⟩
        · intro j hj hne
          rw [hreach, Finset.mem_insert, Finset.mem_union] at hj
          rcases hj with rfl | hju | hjv
          · exact absurd hwj0 hne
          · by_cases heq : m + j = u
            · exact ⟨j0, hj0_mem, by rw [huv, heq]; simp⟩
            · rcases ihu.2.2 j hju heq with ⟨k, hk, hjk⟩
              exact ⟨k, hu_sub hk, hjk⟩
          · by_cases heq : m + j = v
            · exact ⟨j0, hj0_mem, by rw [huv, heq]; simp⟩
            · rcases ihv.2.2 j hjv heq with ⟨k, hk, hjk⟩
              exact ⟨k, hv_sub hk, hjk⟩

private lemma dag_min_gates {m : Nat} (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (g0 : Nat) (hg0 : g0 < C.size) :
    (wireSupp m C (m + g0)).card ≤ (reachGates m C hRB (m + g0)).card + 1 := by
  let D := reachGates m C hRB (m + g0)
  have hprops := reachGates_props C hRB hOr2 (m + g0) (by omega)
  have hg0D : g0 ∈ D := by
    rcases gate_or2_inputs m C hRB hOr2 g0 hg0 with ⟨u, v, _, huv, _, _⟩
    dsimp [D]
    rw [reachGates_gate m C hRB g0 u v hg0 huv]
    exact Finset.mem_insert_self _ _
  let ReadWires : Finset Nat := D.biUnion (fun j => (gateAt C j).inputs.toFinset)
  let Sin : Finset Nat := (wireSupp m C (m + g0)).image Fin.val
  let Sg : Finset Nat := (D.erase g0).image (fun j => m + j)
  have hdisj : Disjoint Sin Sg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨l, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hjeq⟩
    have := l.isLt
    omega
  have hSin_sub : Sin ⊆ ReadWires := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    rcases hprops.2.1 (by omega) l hl with ⟨j, hj, hlj⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, List.mem_toFinset.mpr hlj⟩
  have hSg_sub : Sg ⊆ ReadWires := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_erase.mp hj with ⟨hne, hjD⟩
    rcases hprops.2.2 j hjD (by omega) with ⟨k, hk, hjk⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, List.mem_toFinset.mpr hjk⟩
  have hsub : Sin ∪ Sg ⊆ ReadWires := Finset.union_subset hSin_sub hSg_sub
  have hRW_le : ReadWires.card ≤ 2 * D.card := by
    calc ReadWires.card
        ≤ ∑ j ∈ D, ((gateAt C j).inputs.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ D, 2 := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjc : j < C.size := (hprops.1 j hj).1
          rcases gate_or2_inputs m C hRB hOr2 j hjc with ⟨u, v, _, huv, _, _⟩
          calc ((gateAt C j).inputs.toFinset).card
              ≤ (gateAt C j).inputs.length := List.toFinset_card_le _
            _ = 2 := by rw [huv]; rfl
      _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hSin_card : Sin.card = (wireSupp m C (m + g0)).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hSg_card : Sg.card = D.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_erase_of_mem hg0D]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hSin_card, hSg_card] at hle
  have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨g0, hg0D⟩
  change (wireSupp m C (m + g0)).card ≤ D.card + 1
  omega

private lemma lower_bound_missing_false {n h : Nat} (hh : 2 ≤ h) (hn : n = 2 ^ h + 1)
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hf : Fits n M) (hm : Makes n M C)
    (i0 : Fin n) (hmiss : i0 ∉ M false i0) :
    n ≤ C.size := by
  have h2h4 : 4 ≤ 2 ^ h := by
    have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have hall_i0 : ∀ z : Fin n, z ≠ i0 → z ∈ M false i0 ∧ z ∈ M true z := by
    intro z hne
    rcases (fits_iff_or M i0 z hne.symm).mp (hf i0 z hne.symm) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd h1 hmiss
    · exact ⟨h1, h2⟩
  have hMi0_eq : M false i0 = Finset.univ.erase i0 := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hz; intro heq; subst heq; exact hmiss hz
    · intro hne; exact (hall_i0 z hne).1
  have hMi0_card : (M false i0).card = 2 ^ h := by
    rw [hMi0_eq, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  let G : Fin n → Finset Nat := fun i =>
    (Finset.range C.size).filter (fun j =>
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C (2 * n + j) ∧
      ∀ i' : Fin n, i' ≠ i →
        (⟨2 * i'.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp (2 * n) C (2 * n + j))
  let Gneg : Finset Nat :=
    (Finset.range C.size).filter (fun j =>
      ∀ i' : Fin n, (⟨2 * i'.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp (2 * n) C (2 * n + j))
  have hG_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) G := by
    intro i1 _ i2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [G, Finset.mem_filter, Finset.mem_range] at hj1 hj2
    exact hj1.2.2 i2 hne.symm hj2.2.1
  have hGneg_disj : Disjoint Gneg (Finset.univ.biUnion G) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Gneg, Finset.mem_filter, Finset.mem_range] at hj1
    rcases Finset.mem_biUnion.mp hj2 with ⟨i, _, hji⟩
    simp only [G, Finset.mem_filter, Finset.mem_range] at hji
    exact hj1.2 i hji.2.1
  have htotal_ge : Gneg.card + ∑ i : Fin n, (G i).card ≤ C.size := by
    have hun : (Finset.univ.biUnion G).card = ∑ i : Fin n, (G i).card :=
      Finset.card_biUnion (fun i1 _ i2 _ hne => hG_disj (by simp) (by simp) hne)
    rw [← hun, ← Finset.card_union_of_disjoint hGneg_disj]
    have hsub : Gneg ∪ Finset.univ.biUnion G ⊆ Finset.range C.size := by
      intro j hj
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hji⟩
        exact (Finset.mem_filter.mp hji).1
    calc (Gneg ∪ Finset.univ.biUnion G).card ≤ (Finset.range C.size).card := Finset.card_le_card hsub
      _ = C.size := Finset.card_range C.size
  rcases wireSupp_eq_targetSupp M C hm false i0 with ⟨w0, hw0, hws0⟩
  have hw0_ge : 2 * n ≤ w0 := by
    by_contra hlt
    have hlt' : w0 < 2 * n := by omega
    have hc1 := congrArg Finset.card (wireSupp_input (2 * n) C w0 hlt')
    rw [hws0, card_targetSupp, hMi0_card, Finset.card_singleton] at hc1
    omega
  let g0 := w0 - 2 * n
  have hg0 : g0 < C.size := by omega
  have hw0_eq : 2 * n + g0 = w0 := by omega
  let D0 := reachGates (2 * n) C hm.1 (2 * n + g0)
  have hD0_props := reachGates_props C hm.1 hm.2.1 (2 * n + g0) (by omega)
  have hD0_sub : D0 ⊆ Gneg := by
    intro j hj
    rcases hD0_props.1 j hj with ⟨hjc, hsub⟩
    simp only [Gneg, Finset.mem_filter, Finset.mem_range]
    refine ⟨hjc, fun i' hpi' => ?_⟩
    have hm' := hsub hpi'
    rw [hw0_eq, hws0] at hm'
    by_cases h1 : i' = i0
    · subst h1
      rw [pos_mem_targetSupp] at hm'
      exact hmiss hm'
    · exact other_pos_notMem_targetSupp n i0 i' h1 (M false i0) hm'
  have hD0_card : 2 ^ h - 1 ≤ D0.card := by
    have hmin := dag_min_gates C hm.1 hm.2.1 g0 hg0
    change (wireSupp (2 * n) C (2 * n + g0)).card ≤ D0.card + 1 at hmin
    rw [hw0_eq, hws0, card_targetSupp, hMi0_card] at hmin
    omega
  let U := Finset.univ.erase i0
  let Upos := U.filter (fun z => 1 ≤ (G z).card)
  let Uneg := U.filter (fun z => (G z).card = 0 ∧ z ∉ M false z)
  let Uzero := U.filter (fun z => (G z).card = 0 ∧ z ∈ M false z)
  have hU_card : U.card = 2 ^ h := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]; omega
  have hU_part : U.card ≤ Upos.card + Uneg.card + Uzero.card := by
    have hsub : U ⊆ Upos ∪ Uneg ∪ Uzero := by
      intro z hz
      simp only [Finset.mem_union, Upos, Uneg, Uzero, Finset.mem_filter]
      by_cases h1 : 1 ≤ (G z).card
      · left; left; exact ⟨hz, h1⟩
      · by_cases h2 : z ∈ M false z
        · right; exact ⟨hz, by omega, h2⟩
        · left; right; exact ⟨hz, by omega, h2⟩
    calc U.card ≤ (Upos ∪ Uneg ∪ Uzero).card := Finset.card_le_card hsub
      _ ≤ (Upos ∪ Uneg).card + Uzero.card := Finset.card_union_le _ _
      _ ≤ Upos.card + Uneg.card + Uzero.card := by have := Finset.card_union_le Upos Uneg; omega
  have hUzero_le1 : Uzero.card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < Uzero.card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨z1, hz1, z2, hz2, hne⟩
    have hsingleton : ∀ z ∈ Uzero, M false z = {z} ∧ M true z = {z} := by
      intro z hz
      simp only [Uzero, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hz
      have hz_true : z ∈ M true z := (hall_i0 z hz.1).2
      have hsub_sgl : ∀ b : Bool, z ∈ M b z → M b z = {z} := by
        intro b hzb
        rcases wireSupp_eq_targetSupp M C hm b z with ⟨wz, hwz, hwsz⟩
        have hwz_lt : wz < 2 * n := by
          by_contra hge
          let gz := wz - 2 * n
          have hgz : gz < C.size := by omega
          have hwzeq : 2 * n + gz = wz := by omega
          have hgz_in : gz ∈ G z := by
            simp only [G, Finset.mem_filter, Finset.mem_range]
            refine ⟨hgz, ?_, fun i' hne' => ?_⟩
            · rw [hwzeq, hwsz, pos_mem_targetSupp]; exact hzb
            · rw [hwzeq, hwsz]; exact other_pos_notMem_targetSupp n z i' hne' (M b z)
          have hpos := Finset.card_pos.mpr ⟨gz, hgz_in⟩
          omega
        have hc1 := congrArg Finset.card (wireSupp_input (2 * n) C wz hwz_lt)
        rw [hwsz, card_targetSupp, Finset.card_singleton] at hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨a, ha⟩
        rw [ha] at hzb ⊢
        rw [Finset.mem_singleton] at hzb
        rw [hzb]
      exact ⟨hsub_sgl false hz.2.2, hsub_sgl true hz_true⟩
    have hs1 := (hsingleton z1 hz1).1
    have hs2 := (hsingleton z2 hz2).2
    rcases (fits_iff_or M z1 z2 hne).mp (hf z1 z2 hne) with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [hs2, Finset.mem_singleton] at h2; exact hne h2
    · rw [hs1, Finset.mem_singleton] at h1; exact hne h1.symm
  have hGneg_ge : D0.card + Uneg.card ≤ Gneg.card := by
    have hgate_of : ∀ z ∈ Uneg,
        ∃ g ∈ Gneg \ D0, wireSupp (2 * n) C (2 * n + g) = targetSupp n z (Finset.univ.erase z) := by
      intro z hz
      simp only [Uneg, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hz
      have hMz_eq : M false z = Finset.univ.erase z := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx heq; subst heq; exact hz.2.2 hx
        · intro hne
          rcases (fits_iff_or M z x hne.symm).mp (hf z x hne.symm) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hz.2.2
          · exact h1
      have hMz_card : (M false z).card = 2 ^ h := by
        rw [hMz_eq, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
        omega
      rcases wireSupp_eq_targetSupp M C hm false z with ⟨wz, hwz, hwsz⟩
      have hwz_ge : 2 * n ≤ wz := by
        by_contra hlt
        have hc1 := congrArg Finset.card (wireSupp_input (2 * n) C wz (by omega))
        rw [hwsz, card_targetSupp, hMz_card, Finset.card_singleton] at hc1
        omega
      let gz := wz - 2 * n
      have hgz : gz < C.size := by omega
      have hwzeq : 2 * n + gz = wz := by omega
      refine ⟨gz, ?_, by rw [hwzeq, hwsz, hMz_eq]⟩
      rw [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · simp only [Gneg, Finset.mem_filter, Finset.mem_range]
        refine ⟨hgz, fun i' hpi' => ?_⟩
        rw [hwzeq, hwsz] at hpi'
        by_cases h1 : i' = z
        · subst h1; rw [pos_mem_targetSupp] at hpi'; exact hz.2.2 hpi'
        · exact other_pos_notMem_targetSupp n z i' h1 (M false z) hpi'
      · intro hgzD0
        have hsub := (hD0_props.1 gz hgzD0).2
        have h2i0_in : (⟨2 * i0.val, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C (2 * n + gz) := by
          rw [hwzeq, hwsz, hMz_eq, neg_mem_targetSupp n z i0 hz.1.symm]
          exact Finset.mem_erase.mpr ⟨hz.1.symm, Finset.mem_univ i0⟩
        have h2i0_in0 := hsub h2i0_in
        rw [hw0_eq, hws0] at h2i0_in0
        simp only [targetSupp, Finset.mem_image] at h2i0_in0
        rcases h2i0_in0 with ⟨j, hj, hjeq⟩
        have hv := congrArg Fin.val hjeq
        dsimp only at hv
        by_cases hji0 : j = i0
        · subst hji0; exact hmiss hj
        · simp only [hji0, ↓reduceIte] at hv
          exact hji0 (Fin.ext (by omega))
    choose f hf_mem hf_supp using hgate_of
    have hf_inj : Set.InjOn (fun z => if hz : z ∈ Uneg then f z hz else 0) (Uneg : Set (Fin n)) := by
      intro z1 hz1 z2 hz2 heq
      have hz1' : z1 ∈ Uneg := Finset.mem_coe.mp hz1
      have hz2' : z2 ∈ Uneg := Finset.mem_coe.mp hz2
      dsimp only at heq
      simp only [hz1', hz2', ↓reduceDIte] at heq
      by_contra hne
      have hne' : z2 ≠ z1 := fun h => hne h.symm
      have hs1 := hf_supp z1 hz1'
      have hs2 := hf_supp z2 hz2'
      rw [heq] at hs1
      have hmem : (⟨2 * z2.val, by omega⟩ : Fin (2 * n)) ∈ targetSupp n z1 (Finset.univ.erase z1) := by
        rw [neg_mem_targetSupp n z1 z2 hne']
        exact Finset.mem_erase.mpr ⟨hne', Finset.mem_univ z2⟩
      rw [← hs1, hs2] at hmem
      simp only [targetSupp, Finset.mem_image] at hmem
      rcases hmem with ⟨j, hj, hjeq⟩
      have hv := congrArg Fin.val hjeq
      dsimp only at hv
      by_cases hjz2 : j = z2
      · subst hjz2; exact (Finset.mem_erase.mp hj).1 rfl
      · simp only [hjz2, ↓reduceIte] at hv
        exact hjz2 (Fin.ext (by omega))
    have hcard_sdiff : Uneg.card ≤ (Gneg \ D0).card := by
      refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ Uneg then f z hz else 0) ?_ hf_inj
      intro z hz
      simp only [Finset.mem_coe] at hz ⊢
      simp only [hz, ↓reduceDIte]
      exact hf_mem z hz
    have hsplit := Finset.card_sdiff_add_card_eq_card hD0_sub
    omega
  have hGpos_ge : Upos.card ≤ ∑ i : Fin n, (G i).card := by
    calc Upos.card
        = ∑ _z ∈ Upos, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ Upos, (G z).card := Finset.sum_le_sum (fun z hz => (Finset.mem_filter.mp hz).2)
      _ ≤ ∑ i : Fin n, (G i).card := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  omega

private lemma lower_bound {n h r : Nat} (hn3 : 3 ≤ n) (hh : 2 ≤ h)
    (hlo : 2 ^ h ≤ n) (hhi : n < 2 ^ (h + 1))
    (hrlo : 2 ^ r ≤ 2 ^ (h + 1) - n) (hrhi : 2 ^ (h + 1) - n < 2 ^ (r + 1))
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hf : Fits n M) (hm : Makes n M C) (hs : Shallow n C h) :
    n * (h - r) ≤ C.size := by
  have hr_le_h : r ≤ h := by
    by_contra hgt
    have h1 : 2 ^ (h + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hn_eq : n = 2 ^ h
  · have hsub : 2 ^ (h + 1) - n = 2 ^ h := by rw [hn_eq, Nat.pow_succ]; omega
    rw [hsub] at hrhi
    have hrh : r = h := by
      by_contra hne
      have h1 : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hrh, Nat.sub_self, mul_zero]
    exact Nat.zero_le _
  · by_cases hall : ∀ i : Fin n, i ∈ M false i ∧ i ∈ M true i
    · exact lower_bound_all_self hr_le_h hrhi hhi M C hf hm hs hall
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      rcases hs with ⟨level, hL0, hLG⟩
      have hcard_le : ∀ b : Bool, ∀ i : Fin n, (M b i).card ≤ 2 ^ h := by
        intro b i
        rcases wireSupp_eq_targetSupp M C hm b i with ⟨w, hw, hws⟩
        have hc := card_wireSupp_le_pow_level C hm.1 hm.2.1 level hL0 (fun j hj => (hLG j hj).2) w hw
        rw [hws, card_targetSupp] at hc
        have hLw : level w ≤ h := by
          by_cases hwm : w < 2 * n
          · rw [hL0 w hwm]; omega
          · have heq : 2 * n + (w - 2 * n) = w := by omega
            rw [← heq]; exact (hLG (w - 2 * n) (by omega)).1
        exact le_trans hc (Nat.pow_le_pow_right (by omega) hLw)
      have hn_succ : n = 2 ^ h + 1 := by
        by_cases hmF : i0 ∈ M false i0
        · have hmT : i0 ∉ M true i0 := hi0 hmF
          have hsub : Finset.univ.erase i0 ⊆ M true i0 := by
            intro z hz
            have hne : z ≠ i0 := (Finset.mem_erase.mp hz).1
            rcases (fits_iff_or M z i0 hne).mp (hf z i0 hne) with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2
            · exact absurd h2 hmT
          have hge : n - 1 ≤ (M true i0).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin] at this
            exact this
          have := hcard_le true i0
          omega
        · have hsub : Finset.univ.erase i0 ⊆ M false i0 := by
            intro z hz
            have hne : z ≠ i0 := (Finset.mem_erase.mp hz).1
            rcases (fits_iff_or M i0 z hne.symm).mp (hf i0 z hne.symm) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hmF
            · exact h1
          have hge : n - 1 ≤ (M false i0).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin] at this
            exact this
          have := hcard_le false i0
          omega
      have hr_eq : r = h - 1 := by
        have hsub : 2 ^ (h + 1) - n = 2 ^ h - 1 := by rw [hn_succ, Nat.pow_succ]; omega
        rw [hsub] at hrlo hrhi
        have hlt_h : r < h := by
          by_contra hge
          have h1 : 2 ^ h ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
          omega
        have hge_hm1 : h - 1 ≤ r := by
          by_contra hlt
          have h1 : 2 ^ (r + 1) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ h = 2 * 2 ^ (h - 1) := by
            have heq : h = (h - 1) + 1 := by omega
            (conv_lhs => rw [heq, Nat.pow_succ]); ring
          have hpos : 2 ≤ 2 ^ (h - 1) := by
            have : 2 ^ 1 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          omega
        omega
      have hhr1 : h - r = 1 := by omega
      rw [hhr1, mul_one]
      by_cases hmF : i0 ∈ M false i0
      · have hmT : i0 ∉ M true i0 := hi0 hmF
        exact lower_bound_missing_false hh hn_succ (fun b => M (!b)) C (fits_flip M hf) (makes_flip M C hm) i0 hmT
      · exact lower_bound_missing_false hh hn_succ M C hf hm i0 hmF

private structure Built (m H : Nat) where
  gates : List Gate
  lvl : Nat → Nat
  supp : Nat → Finset (Fin m)
  hRB : ReadsBack m { gates := gates, output := 0 }
  hOr2 : ∀ g ∈ gates, g.op = GateOp.or ∧ g.inputs.length = 2
  hLvl0 : ∀ w < m, lvl w = 0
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
    (hu : ∀ i, u i < m + B.gates.length ∧ B.lvl (u i) < H)
    (hv : ∀ i, v i < m + B.gates.length ∧ B.lvl (v i) < H) :
    ∃ (B' : Built m H) (out : Fin N → Nat),
      Extends B B' ∧
      B'.gates.length = B.gates.length + N ∧
      ∀ i, out i < m + B'.gates.length ∧
           B'.lvl (out i) = max (B.lvl (u i)) (B.lvl (v i)) + 1 ∧
           B'.supp (out i) = B.supp (u i) ∪ B.supp (v i) := by
  induction N with
  | zero =>
      exact ⟨B, fun i => Fin.elim0 i, Extends.refl B, by omega, fun i => Fin.elim0 i⟩
  | succ k ih =>
      let u0 : Fin k → Nat := fun i => u ⟨i.val, by omega⟩
      let v0 : Fin k → Nat := fun i => v ⟨i.val, by omega⟩
      rcases ih u0 v0 (fun i => hu ⟨i.val, by omega⟩) (fun i => hv ⟨i.val, by omega⟩) with
        ⟨B1, out1, hExt1, hLen1, hSpec1⟩
      let ik : Fin (k + 1) := ⟨k, by omega⟩
      have huk : u ik < m + B1.gates.length := by have := (hu ik).1; omega
      have hvk : v ik < m + B1.gates.length := by have := (hv ik).1; omega
      have hlu_eq : B1.lvl (u ik) = B.lvl (u ik) := (hExt1.2 (u ik) (hu ik).1).1
      have hlv_eq : B1.lvl (v ik) = B.lvl (v ik) := (hExt1.2 (v ik) (hv ik).1).1
      have hsu_eq : B1.supp (u ik) = B.supp (u ik) := (hExt1.2 (u ik) (hu ik).1).2
      have hsv_eq : B1.supp (v ik) = B.supp (v ik) := (hExt1.2 (v ik) (hv ik).1).2
      let B2 := B1.pushOr (u ik) (v ik) huk hvk (by rw [hlu_eq]; exact (hu ik).2) (by rw [hlv_eq]; exact (hv ik).2)
      have hExt2 : Extends B1 B2 := Extends.pushOr B1 _ _ _ _ _ _
      let out2 : Fin (k + 1) → Nat := fun i =>
        if hi : i.val < k then out1 ⟨i.val, hi⟩ else m + B1.gates.length
      refine ⟨B2, out2, hExt1.trans hExt2, by dsimp [B2]; rw [pushOr_len, hLen1]; omega, ?_⟩
      intro i
      by_cases hi : i.val < k
      · have hsp := hSpec1 ⟨i.val, hi⟩
        have hlt : out1 ⟨i.val, hi⟩ < m + B1.gates.length := hsp.1
        have hlen2 : B2.gates.length = B1.gates.length + 1 := pushOr_len B1 _ _ _ _ _ _
        simp only [out2, hi, ↓reduceDIte]
        refine ⟨by omega, ?_, ?_⟩
        · rw [(hExt2.2 _ hlt).1]; exact hsp.2.1
        · rw [(hExt2.2 _ hlt).2]; exact hsp.2.2
      · have hieq : i = ik := Fin.ext (by have := i.isLt; dsimp [ik]; omega)
        subst hieq
        simp only [out2, hi, ↓reduceDIte]
        have hlen2 : B2.gates.length = B1.gates.length + 1 := pushOr_len B1 _ _ _ _ _ _
        refine ⟨by omega, ?_, ?_⟩
        · dsimp [B2]; rw [pushOr_new_lvl, hlu_eq, hlv_eq]
        · dsimp [B2]; rw [pushOr_new_supp, hsu_eq, hsv_eq]

private lemma biUnion_le_split {α : Type} [DecidableEq α] (d : Nat) (f : Fin (2 ^ (d + 1)) → Finset α)
    (t' : Fin (2 ^ d)) :
    (Finset.univ.filter (fun s : Fin (2 ^ (d + 1)) => s.val ≤ 2 ^ d + t'.val)).biUnion f =
    (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ 2 ^ d - 1)).biUnion
      (fun s => f ⟨s.val, by have _h2p : 2 ^ (d + 1) = 2 * 2 ^ d := (by rw [Nat.pow_succ]; ring); have := s.isLt; omega⟩) ∪
    (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ t'.val)).biUnion
      (fun s => f ⟨2 ^ d + s.val, by have _h2p : 2 ^ (d + 1) = 2 * 2 ^ d := (by rw [Nat.pow_succ]; ring); have := s.isLt; omega⟩) := by
  have h2p : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, hx⟩
    by_cases hlt : s.val < 2 ^ d
    · left
      exact ⟨⟨s.val, hlt⟩, by omega, hx⟩
    · right
      refine ⟨⟨s.val - 2 ^ d, by have := s.isLt; omega⟩, by dsimp only; omega, ?_⟩
      have : (⟨2 ^ d + (s.val - 2 ^ d), by have := s.isLt; omega⟩ : Fin (2 ^ (d + 1))) = s :=
        Fin.ext (by dsimp only; omega)
      rwa [this]
  · rintro (⟨s, _, hx⟩ | ⟨s, hs, hx⟩)
    · exact ⟨⟨s.val, by have := s.isLt; omega⟩, by have := s.isLt; dsimp only; omega, hx⟩
    · exact ⟨⟨2 ^ d + s.val, by have := s.isLt; omega⟩, by dsimp only; omega, hx⟩

private lemma biUnion_pair_even {α : Type} [DecidableEq α] (d : Nat) (f : Fin (2 ^ (d + 1)) → Finset α)
    (i : Fin (2 ^ d)) :
    (Finset.univ.filter (fun s : Fin (2 ^ (d + 1)) => s.val ≤ 2 * i.val + 1)).biUnion f =
    (Finset.univ.filter (fun q : Fin (2 ^ d) => q.val ≤ i.val)).biUnion
      (fun q => f ⟨2 * q.val, by have _h2p : 2 ^ (d + 1) = 2 * 2 ^ d := (by rw [Nat.pow_succ]; ring); have := q.isLt; omega⟩ ∪
        f ⟨2 * q.val + 1, by have _h2p : 2 ^ (d + 1) = 2 * 2 ^ d := (by rw [Nat.pow_succ]; ring); have := q.isLt; omega⟩) := by
  have h2p : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨s, hs, hx⟩
    refine ⟨⟨s.val / 2, by have := s.isLt; omega⟩, by dsimp only; omega, ?_⟩
    by_cases hev : s.val % 2 = 0
    · left
      have : (⟨2 * (s.val / 2), by have := s.isLt; omega⟩ : Fin (2 ^ (d + 1))) = s :=
        Fin.ext (by dsimp only; omega)
      rwa [this]
    · right
      have : (⟨2 * (s.val / 2) + 1, by have := s.isLt; omega⟩ : Fin (2 ^ (d + 1))) = s :=
        Fin.ext (by dsimp only; omega)
      rwa [this]
  · rintro ⟨q, hq, hx | hx⟩
    · exact ⟨⟨2 * q.val, by have := q.isLt; omega⟩, by dsimp only; omega, hx⟩
    · exact ⟨⟨2 * q.val + 1, by have := q.isLt; omega⟩, by dsimp only; omega, hx⟩

private lemma build_UP_pair {m H : Nat} (d : Nat) :
    (∀ (B : Built m H) (base : Nat) (hbase : base + d ≤ H)
      (inp : Fin (2 ^ d) → Nat)
      (hinp : ∀ t, inp t < m + B.gates.length ∧ B.lvl (inp t) ≤ base),
      ∃ (B' : Built m H) (out : Fin (2 ^ d) → Nat),
        Extends B B' ∧
        B'.gates.length + 4 ≤ B.gates.length + 4 * 2 ^ d ∧
        ∀ t, out t < m + B'.gates.length ∧
             B'.lvl (out t) ≤ base + d ∧
             B'.supp (out t) =
               (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ t.val)).biUnion (fun s => B.supp (inp s))) ∧
    (∀ (B : Built m H) (base : Nat) (hbase : base + d + 1 ≤ H)
      (inp : Fin (2 ^ d) → Nat)
      (hinp : ∀ t, inp t < m + B.gates.length ∧ B.lvl (inp t) ≤ base),
      ∃ (B' : Built m H) (out : Fin (2 ^ d) → Nat),
        Extends B B' ∧
        B'.gates.length + 3 ≤ B.gates.length + 3 * 2 ^ d ∧
        (∀ t, out t < m + B'.gates.length ∧
              B'.lvl (out t) ≤ base + d + 1 ∧
              B'.supp (out t) =
                (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ t.val)).biUnion (fun s => B.supp (inp s))) ∧
        B'.lvl (out ⟨2 ^ d - 1, Nat.sub_lt (Nat.two_pow_pos d) (by omega)⟩) ≤ base + d) := by
  induction d with
  | zero =>
      constructor
      · intro B base _ inp hinp
        refine ⟨B, inp, Extends.refl B, by norm_num, fun t => ?_⟩
        refine ⟨(hinp t).1, by have := (hinp t).2; omega, ?_⟩
        have ht0 : t = ⟨0, by norm_num⟩ := Fin.ext (by have := t.isLt; omega)
        subst ht0
        have hfilt : Finset.univ.filter (fun s : Fin (2 ^ 0) => s.val ≤ 0) = {⟨0, by norm_num⟩} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have := s.isLt; omega
        rw [hfilt, Finset.singleton_biUnion]
      · intro B base _ inp hinp
        refine ⟨B, inp, Extends.refl B, by norm_num, fun t => ?_, ?_⟩
        · refine ⟨(hinp t).1, by have := (hinp t).2; omega, ?_⟩
          have ht0 : t = ⟨0, by norm_num⟩ := Fin.ext (by have := t.isLt; omega)
          subst ht0
          have hfilt : Finset.univ.filter (fun s : Fin (2 ^ 0) => s.val ≤ 0) = {⟨0, by norm_num⟩} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            have := s.isLt; omega
          rw [hfilt, Finset.singleton_biUnion]
        · exact (hinp ⟨0, by norm_num⟩).2
  | succ d ih =>
      rcases ih with ⟨ih0, ih1⟩
      have h2p : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
      constructor
      · intro B base hbase inp hinp
        let inpL : Fin (2 ^ d) → Nat := fun s => inp ⟨s.val, by have := s.isLt; omega⟩
        let inpR : Fin (2 ^ d) → Nat := fun s => inp ⟨2 ^ d + s.val, by have := s.isLt; omega⟩
        rcases ih1 B base (by omega) inpL (fun s => hinp _) with ⟨B1, outL, hE1, hSz1, hSpL, hTotL⟩
        rcases ih0 B1 base (by omega) inpR (fun s => by
          have h0 := hinp ⟨2 ^ d + s.val, by have := s.isLt; omega⟩
          exact ⟨by have := h0.1; have := hE1.1; dsimp [inpR]; omega, by dsimp [inpR]; rw [(hE1.2 _ h0.1).1]; exact h0.2⟩) with
          ⟨B2, outR, hE2, hSz2, hSpR⟩
        let lastIdx : Fin (2 ^ d) := ⟨2 ^ d - 1, Nat.sub_lt (Nat.two_pow_pos d) (by omega)⟩
        let totL := outL lastIdx
        have htotL_lt : totL < m + B2.gates.length := by have := (hSpL lastIdx).1; have := hE2.1; omega
        have htotL_lvl : B2.lvl totL ≤ base + d := by
          rw [(hE2.2 totL (hSpL lastIdx).1).1]; exact hTotL
        have htotL_supp : B2.supp totL =
            (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ 2 ^ d - 1)).biUnion (fun s => B.supp (inpL s)) := by
          rw [(hE2.2 totL (hSpL lastIdx).1).2]; exact (hSpL lastIdx).2.2
        rcases pushOrArray (2 ^ d) B2 (fun _ => totL) outR
          (fun _ => ⟨htotL_lt, by omega⟩)
          (fun s => ⟨(hSpR s).1, by have := (hSpR s).2.1; omega⟩) with
          ⟨B3, outR2, hE3, hLen3, hSpR2⟩
        let out : Fin (2 ^ (d + 1)) → Nat := fun t =>
          if ht : t.val < 2 ^ d then outL ⟨t.val, ht⟩ else outR2 ⟨t.val - 2 ^ d, by have := t.isLt; omega⟩
        have hE13 : Extends B B3 := (hE1.trans hE2).trans hE3
        have hE123 : Extends B1 B3 := hE2.trans hE3
        refine ⟨B3, out, hE13, ?_, ?_⟩
        · omega
        · intro t
          by_cases ht : t.val < 2 ^ d
          · simp only [out, ht, ↓reduceDIte]
            have hsL := hSpL ⟨t.val, ht⟩
            refine ⟨by have := hE123.1; omega, ?_, ?_⟩
            · rw [(hE123.2 _ hsL.1).1]; exact hsL.2.1
            · rw [(hE123.2 _ hsL.1).2, hsL.2.2]
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨s, hs, hx⟩
                exact ⟨⟨s.val, by have := s.isLt; omega⟩, hs, hx⟩
              · rintro ⟨s, hs, hx⟩
                exact ⟨⟨s.val, by omega⟩, hs, hx⟩
          · simp only [out, ht, ↓reduceDIte]
            let t' : Fin (2 ^ d) := ⟨t.val - 2 ^ d, by have := t.isLt; omega⟩
            have hsR2 := hSpR2 t'
            have hsR := hSpR t'
            refine ⟨hsR2.1, ?_, ?_⟩
            · rw [hsR2.2.1]; have := hsR.2.1; omega
            · rw [hsR2.2.2, htotL_supp, hsR.2.2]
              have hcongr : (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ t'.val)).biUnion
                  (fun s => B1.supp (inpR s)) =
                  (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ t'.val)).biUnion
                  (fun s => B.supp (inpR s)) := by
                refine Finset.biUnion_congr rfl (fun s _ => ?_)
                exact (hE1.2 _ (hinp _).1).2
              rw [hcongr]
              have ht_eq : t.val = 2 ^ d + t'.val := by dsimp [t']; omega
              rw [ht_eq]
              exact (biUnion_le_split d (fun s => B.supp (inp s)) t').symm
      · intro B base hbase inp hinp
        let ev : Fin (2 ^ d) → Nat := fun q => inp ⟨2 * q.val, by have := q.isLt; omega⟩
        let od : Fin (2 ^ d) → Nat := fun q => inp ⟨2 * q.val + 1, by have := q.isLt; omega⟩
        rcases pushOrArray (2 ^ d) B ev od
          (fun q => by have hq := hinp ⟨2 * q.val, by have := q.isLt; omega⟩; exact ⟨hq.1, by have := hq.2; dsimp [ev]; omega⟩)
          (fun q => by have hq := hinp ⟨2 * q.val + 1, by have := q.isLt; omega⟩; exact ⟨hq.1, by have := hq.2; dsimp [od]; omega⟩) with
          ⟨B1, paired, hE1, hLen1, hSp1⟩
        rcases ih0 B1 (base + 1) (by omega) paired (fun q => ⟨(hSp1 q).1, by
          rw [(hSp1 q).2.1]
          have h1 := (hinp ⟨2 * q.val, by have := q.isLt; omega⟩).2
          have h2 := (hinp ⟨2 * q.val + 1, by have := q.isLt; omega⟩).2
          dsimp only [ev, od]; omega⟩) with ⟨B2, up', hE2, hSz2, hSp2⟩
        let cnt := 2 ^ d - 1
        let prevUp : Fin cnt → Nat := fun q => up' ⟨q.val, by have := q.isLt; omega⟩
        let nextEv : Fin cnt → Nat := fun q => inp ⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩
        have hE12 : Extends B B2 := hE1.trans hE2
        rcases pushOrArray cnt B2 prevUp nextEv
          (fun q => by have hq := hSp2 ⟨q.val, by have := q.isLt; omega⟩; exact ⟨hq.1, by dsimp [prevUp]; omega⟩)
          (fun q => by
            have hq := hinp ⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩
            exact ⟨by have := hE12.1; dsimp [nextEv]; omega, by dsimp [nextEv]; rw [(hE12.2 _ hq.1).1]; omega⟩) with
          ⟨B3, evenOut, hE3, hLen3, hSp3⟩
        let out : Fin (2 ^ (d + 1)) → Nat := fun t =>
          if ht0 : t.val = 0 then inp ⟨0, Nat.two_pow_pos (d + 1)⟩
          else if hev : t.val % 2 = 1 then up' ⟨t.val / 2, by have := t.isLt; omega⟩
          else evenOut ⟨t.val / 2 - 1, by have := t.isLt; dsimp [cnt]; omega⟩
        have hE13 : Extends B B3 := hE12.trans hE3
        have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        refine ⟨B3, out, hE13, ?_, ?_, ?_⟩
        · dsimp [cnt] at hLen3; omega
        · intro t
          by_cases ht0 : t.val = 0
          · simp only [out, ht0, ↓reduceDIte]
            have h0 := hinp ⟨0, Nat.two_pow_pos (d + 1)⟩
            refine ⟨by have := hE13.1; omega, ?_, ?_⟩
            · rw [(hE13.2 _ h0.1).1]; omega
            · rw [(hE13.2 _ h0.1).2]
              have hfilt : Finset.univ.filter (fun s : Fin (2 ^ (d + 1)) => s.val ≤ 0) =
                  {⟨0, Nat.two_pow_pos (d + 1)⟩} := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
                omega
              rw [hfilt, Finset.singleton_biUnion]
          · by_cases hev : t.val % 2 = 1
            · simp only [out, ht0, hev, ↓reduceDIte]
              let q : Fin (2 ^ d) := ⟨t.val / 2, by have := t.isLt; omega⟩
              have hsp := hSp2 q
              refine ⟨by change up' q < m + B3.gates.length; have := hsp.1; have := hE3.1; omega, ?_, ?_⟩
              · rw [(hE3.2 _ hsp.1).1]; have := hsp.2.1; omega
              · rw [(hE3.2 _ hsp.1).2, hsp.2.2]
                have hcongr : (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                    (fun s => B1.supp (paired s)) =
                    (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                    (fun s => B.supp (ev s) ∪ B.supp (od s)) :=
                  Finset.biUnion_congr rfl (fun s _ => (hSp1 s).2.2)
                rw [hcongr]
                have ht_eq : t.val = 2 * q.val + 1 := by dsimp [q]; omega
                rw [ht_eq]
                exact (biUnion_pair_even d (fun s => B.supp (inp s)) q).symm
            · simp only [out, ht0, hev, ↓reduceDIte]
              let q : Fin cnt := ⟨t.val / 2 - 1, by have := t.isLt; dsimp [cnt]; omega⟩
              have hsp := hSp3 q
              have hsp2 := hSp2 ⟨q.val, by have := q.isLt; omega⟩
              have hqIn := hinp ⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩
              refine ⟨hsp.1, ?_, ?_⟩
              · rw [hsp.2.1]
                dsimp only [prevUp, nextEv]
                rw [(hE12.2 _ hqIn.1).1]
                have := hsp2.2.1; have := hqIn.2; omega
              · rw [hsp.2.2]
                dsimp only [prevUp, nextEv]
                rw [hsp2.2.2, (hE12.2 _ hqIn.1).2]
                have hcongr : (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                    (fun s => B1.supp (paired s)) =
                    (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                    (fun s => B.supp (ev s) ∪ B.supp (od s)) :=
                  Finset.biUnion_congr rfl (fun s _ => (hSp1 s).2.2)
                rw [hcongr, ← biUnion_pair_even d (fun s => B.supp (inp s)) ⟨q.val, by have := q.isLt; omega⟩]
                have ht_eq : t.val = 2 * (q.val + 1) := by dsimp [q]; omega
                ext x
                simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨s, hs, hx⟩ | hx)
                  · exact ⟨s, by omega, hx⟩
                  · exact ⟨⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩, by dsimp only; omega, hx⟩
                · rintro ⟨s, hs, hx⟩
                  by_cases hlt : s.val ≤ 2 * q.val + 1
                  · left; exact ⟨s, hlt, hx⟩
                  · right
                    have hseq : s = ⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rwa [← hseq]
        · have hlast_ne0 : 2 ^ (d + 1) - 1 ≠ 0 := by omega
          have hlast_odd : (2 ^ (d + 1) - 1) % 2 = 1 := by omega
          simp only [out, hlast_ne0, hlast_odd, ↓reduceDIte]
          let qlast : Fin (2 ^ d) := ⟨(2 ^ (d + 1) - 1) / 2, by omega⟩
          have hsp := hSp2 qlast
          rw [(hE3.2 _ hsp.1).1]
          have := hsp.2.1; omega

private lemma build_SP0 {m H : Nat} (d : Nat) (hd : d ≤ H) :
    ∀ (B : Built m H) (negW posW : Fin (2 ^ d) → Nat)
      (hneg : ∀ t, negW t < m + B.gates.length ∧ B.lvl (negW t) = 0)
      (hpos : ∀ t, posW t < m + B.gates.length ∧ B.lvl (posW t) = 0),
      ∃ (B' : Built m H) (tot : Nat) (pref : Fin (2 ^ d) → Nat),
        Extends B B' ∧
        B'.gates.length ≤ B.gates.length + 5 * 2 ^ d ∧
        tot < m + B'.gates.length ∧
        B'.lvl tot ≤ d ∧
        B'.supp tot = Finset.univ.biUnion (fun s : Fin (2 ^ d) => B.supp (negW s)) ∧
        ∀ t : Fin (2 ^ d),
          pref t < m + B'.gates.length ∧
          B'.lvl (pref t) ≤ d ∧
          B'.supp (pref t) =
            (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val < t.val)).biUnion (fun s => B.supp (negW s)) ∪
            B.supp (posW t) := by
  induction d with
  | zero =>
      intro B negW posW hneg hpos
      refine ⟨B, negW ⟨0, by norm_num⟩, posW, Extends.refl B, by norm_num,
        (hneg ⟨0, by norm_num⟩).1, by rw [(hneg _).2], ?_, ?_⟩
      · have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by norm_num⟩} := by
          ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
          have := s.isLt; omega
        rw [huniv, Finset.singleton_biUnion]
      · intro t
        refine ⟨(hpos t).1, by rw [(hpos t).2], ?_⟩
        have hemp : Finset.univ.filter (fun s : Fin (2 ^ 0) => s.val < t.val) = ∅ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := t.isLt; omega
        rw [hemp, Finset.biUnion_empty, Finset.empty_union]
  | succ d1 ih =>
      cases d1 with
      | zero =>
          intro B negW posW hneg hpos
          let i0 : Fin (2 ^ 1) := ⟨0, by norm_num⟩
          let i1 : Fin (2 ^ 1) := ⟨1, by norm_num⟩
          let B1 := B.pushOr (negW i0) (negW i1) (hneg i0).1 (hneg i1).1
            (by rw [(hneg i0).2]; omega) (by rw [(hneg i1).2]; omega)
          have hE1 : Extends B B1 := Extends.pushOr B _ _ _ _ _ _
          have hlen1 : B1.gates.length = B.gates.length + 1 := pushOr_len B _ _ _ _ _ _
          let B2 := B1.pushOr (negW i0) (posW i1) (by have := (hneg i0).1; omega)
            (by have := (hpos i1).1; omega)
            (by rw [(hE1.2 _ (hneg i0).1).1, (hneg i0).2]; omega)
            (by rw [(hE1.2 _ (hpos i1).1).1, (hpos i1).2]; omega)
          have hE2 : Extends B1 B2 := Extends.pushOr B1 _ _ _ _ _ _
          have hlen2 : B2.gates.length = B1.gates.length + 1 := pushOr_len B1 _ _ _ _ _ _
          let tot := m + B.gates.length
          let pref : Fin (2 ^ 1) → Nat := fun t => if t.val = 0 then posW i0 else m + B1.gates.length
          refine ⟨B2, tot, pref, hE1.trans hE2, by omega, by dsimp [tot]; omega, ?_, ?_, ?_⟩
          · rw [(hE2.2 tot (by dsimp [tot]; omega)).1]
            dsimp [B1, tot]; rw [pushOr_new_lvl, (hneg i0).2, (hneg i1).2]; norm_num
          · rw [(hE2.2 tot (by dsimp [tot]; omega)).2]
            dsimp [B1, tot]; rw [pushOr_new_supp]
            ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro (hx | hx)
              · exact ⟨i0, hx⟩
              · exact ⟨i1, hx⟩
            · rintro ⟨s, hx⟩
              by_cases hs0 : s.val = 0
              · left; have : s = i0 := Fin.ext hs0; rwa [← this]
              · right; have : s = i1 := Fin.ext (by have := s.isLt; norm_num at this; dsimp [i1]; omega); rwa [← this]
          · intro t
            by_cases ht0 : t.val = 0
            · have hteq : t = i0 := Fin.ext ht0
              subst hteq
              have hpref0 : pref i0 = posW i0 := by dsimp [pref, i0]
              rw [hpref0]
              refine ⟨by have := (hpos i0).1; omega, ?_, ?_⟩
              · rw [((hE1.trans hE2).2 _ (hpos i0).1).1, (hpos i0).2]; omega
              · rw [((hE1.trans hE2).2 _ (hpos i0).1).2]
                have hemp : Finset.univ.filter (fun s : Fin (2 ^ 1) => s.val < i0.val) = ∅ := by
                  ext s; simp [i0]
                rw [hemp, Finset.biUnion_empty, Finset.empty_union]
            · have hteq : t = i1 := Fin.ext (by have := t.isLt; norm_num at this; dsimp [i1]; omega)
              subst hteq
              have hpref1 : pref i1 = m + B1.gates.length := by dsimp [pref, i1]
              rw [hpref1]
              refine ⟨by omega, ?_, ?_⟩
              · dsimp [B2]; rw [pushOr_new_lvl, (hE1.2 _ (hneg i0).1).1, (hE1.2 _ (hpos i1).1).1,
                  (hneg i0).2, (hpos i1).2]; norm_num
              · dsimp [B2]; rw [pushOr_new_supp, (hE1.2 _ (hneg i0).1).2, (hE1.2 _ (hpos i1).1).2]
                congr 1
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, i1]
                constructor
                · intro hx; exact ⟨i0, by dsimp [i0]; omega, hx⟩
                · rintro ⟨s, hs, hx⟩
                  have hseq : s = i0 := Fin.ext (by dsimp [i0]; omega)
                  rwa [← hseq]
      | succ d =>
          intro B negW posW hneg hpos
          have h2p1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
          have h2p2 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [Nat.pow_succ, Nat.pow_succ]; ring
          have h2p_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          let negEv : Fin (2 ^ d) → Nat := fun q => negW ⟨2 * q.val, by have := q.isLt; omega⟩
          let negOd : Fin (2 ^ d) → Nat := fun q => negW ⟨2 * q.val + 1, by have := q.isLt; omega⟩
          let posOd : Fin (2 ^ d) → Nat := fun q => posW ⟨2 * q.val + 1, by have := q.isLt; omega⟩
          rcases pushOrArray (2 ^ d) B negEv negOd
            (fun q => by have hq := hneg ⟨2 * q.val, by have := q.isLt; omega⟩; exact ⟨hq.1, by dsimp [negEv]; omega⟩)
            (fun q => by have hq := hneg ⟨2 * q.val + 1, by have := q.isLt; omega⟩; exact ⟨hq.1, by dsimp [negOd]; omega⟩) with
            ⟨B1, negP, hE1, hLen1, hSpNegP⟩
          rcases pushOrArray (2 ^ d) B1 negEv posOd
            (fun q => by
              have hq := hneg ⟨2 * q.val, by have := q.isLt; omega⟩
              exact ⟨by have := hE1.1; dsimp [negEv]; omega, by dsimp [negEv]; rw [(hE1.2 _ hq.1).1, hq.2]; omega⟩)
            (fun q => by
              have hq := hpos ⟨2 * q.val + 1, by have := q.isLt; omega⟩
              exact ⟨by have := hE1.1; dsimp [posOd]; omega, by dsimp [posOd]; rw [(hE1.2 _ hq.1).1, hq.2]; omega⟩) with
            ⟨B2, posP, hE2, hLen2, hSpPosP⟩
          have hE02 : Extends B B2 := hE1.trans hE2
          rcases (build_UP_pair d).1 B2 1 (by omega) negP (fun q => ⟨by have := (hSpNegP q).1; have := hE2.1; omega, by
            rw [(hE2.2 _ (hSpNegP q).1).1, (hSpNegP q).2.1]
            have h1 := (hneg ⟨2 * q.val, by have := q.isLt; omega⟩).2
            have h2 := (hneg ⟨2 * q.val + 1, by have := q.isLt; omega⟩).2
            dsimp only [negEv, negOd]; rw [h1, h2]; norm_num⟩) with
            ⟨B3, upP, hE3, hSz3, hSpUpP⟩
          have hE03 : Extends B B3 := hE02.trans hE3
          let cnt := 2 ^ d - 1
          rcases pushOrArray cnt B3
            (fun q => upP ⟨q.val, by have := q.isLt; omega⟩)
            (fun q => posW ⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩)
            (fun q => by have hq := hSpUpP ⟨q.val, by have := q.isLt; omega⟩; exact ⟨hq.1, by omega⟩)
            (fun q => by
              have hq := hpos ⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩
              exact ⟨by have := hE03.1; omega, by rw [(hE03.2 _ hq.1).1, hq.2]; omega⟩) with
            ⟨B4, prefLeven, hE4, hLen4, hSpLeven⟩
          have hE04 : Extends B B4 := hE03.trans hE4
          have hE24 : Extends B2 B4 := hE3.trans hE4
          rcases pushOrArray cnt B4
            (fun q => upP ⟨q.val, by have := q.isLt; omega⟩)
            (fun q => posP ⟨q.val + 1, by have := q.isLt; dsimp [cnt] at *; omega⟩)
            (fun q => by
              have hq := hSpUpP ⟨q.val, by have := q.isLt; omega⟩
              exact ⟨by have := hE4.1; omega, by rw [(hE4.2 _ hq.1).1]; omega⟩)
            (fun q => by
              let q1 : Fin (2 ^ d) := ⟨q.val + 1, by have := q.isLt; dsimp [cnt] at *; omega⟩
              have hq := hSpPosP q1
              have hn1 := hneg ⟨2 * q1.val, by have := q1.isLt; omega⟩
              have hp1 := hpos ⟨2 * q1.val + 1, by have := q1.isLt; omega⟩
              exact ⟨by change posP q1 < m + B4.gates.length; have := hq.1; have := hE24.1; omega, by
                rw [(hE24.2 _ hq.1).1, hq.2.1]
                dsimp only [negEv, posOd]
                rw [(hE1.2 _ hn1.1).1, (hE1.2 _ hp1.1).1, hn1.2, hp1.2]; omega⟩) with
            ⟨B5, prefLodd, hE5, hLen5, hSpLodd⟩
          have hE05 : Extends B B5 := hE04.trans hE5
          have hE35 : Extends B3 B5 := hE4.trans hE5
          have hE25 : Extends B2 B5 := hE24.trans hE5
          let negR : Fin (2 ^ (d + 1)) → Nat := fun s => negW ⟨2 ^ (d + 1) + s.val, by have := s.isLt; omega⟩
          let posR : Fin (2 ^ (d + 1)) → Nat := fun s => posW ⟨2 ^ (d + 1) + s.val, by have := s.isLt; omega⟩
          rcases ih (by omega) B5 negR posR
            (fun s => by
              have hs := hneg ⟨2 ^ (d + 1) + s.val, by have := s.isLt; omega⟩
              exact ⟨by have := hE05.1; dsimp [negR]; omega, by dsimp [negR]; rw [(hE05.2 _ hs.1).1, hs.2]⟩)
            (fun s => by
              have hs := hpos ⟨2 ^ (d + 1) + s.val, by have := s.isLt; omega⟩
              exact ⟨by have := hE05.1; dsimp [posR]; omega, by dsimp [posR]; rw [(hE05.2 _ hs.1).1, hs.2]⟩) with
            ⟨B6, totR, prefR, hE6, hSz6, htotR_lt, htotR_lvl, htotR_supp, hSpR⟩
          have hE36 : Extends B3 B6 := hE35.trans hE6
          let lastQ : Fin (2 ^ d) := ⟨2 ^ d - 1, Nat.sub_lt (Nat.two_pow_pos d) (by omega)⟩
          let totL := upP lastQ
          have htotL_lt : totL < m + B6.gates.length := by have := (hSpUpP lastQ).1; have := hE36.1; omega
          have htotL_lvl : B6.lvl totL ≤ d + 1 := by
            dsimp only [totL]
            rw [(hE36.2 (upP lastQ) (hSpUpP lastQ).1).1]; have := (hSpUpP lastQ).2.1; omega
          have htotL_supp : B6.supp totL =
              (Finset.univ.filter (fun s : Fin (2 ^ (d + 1)) => s.val < 2 ^ (d + 1))).biUnion
                (fun s => B.supp (negW ⟨s.val, by have := s.isLt; omega⟩)) := by
            rw [(hE36.2 totL (hSpUpP lastQ).1).2, (hSpUpP lastQ).2.2]
            have hcongr : (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ lastQ.val)).biUnion
                (fun s => B2.supp (negP s)) =
                (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ lastQ.val)).biUnion
                (fun s => B.supp (negEv s) ∪ B.supp (negOd s)) :=
              Finset.biUnion_congr rfl (fun s _ => by rw [(hE2.2 _ (hSpNegP s).1).2, (hSpNegP s).2.2])
            rw [hcongr]
            have heq := biUnion_pair_even d (fun s : Fin (2 ^ (d + 1)) => B.supp (negW ⟨s.val, by have := s.isLt; omega⟩)) lastQ
            rw [← heq]
            congr 1; ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastQ]
            have := s.isLt; omega
          let B7 := B6.pushOr totL totR htotL_lt htotR_lt (by omega) (by omega)
          have hE7 : Extends B6 B7 := Extends.pushOr B6 _ _ _ _ _ _
          have hlen7 : B7.gates.length = B6.gates.length + 1 := pushOr_len B6 _ _ _ _ _ _
          rcases pushOrArray (2 ^ (d + 1)) B7 (fun _ => totL) prefR
            (fun _ => ⟨by have := hE7.1; omega, by rw [(hE7.2 _ htotL_lt).1]; omega⟩)
            (fun s => ⟨by have := (hSpR s).1; have := hE7.1; omega, by rw [(hE7.2 _ (hSpR s).1).1]; have := (hSpR s).2.1; omega⟩) with
            ⟨B8, prefRfull, hE8, hLen8, hSpRfull⟩
          have hE08 : Extends B B8 := ((hE05.trans hE6).trans hE7).trans hE8
          have hE28 : Extends B2 B8 := ((hE25.trans hE6).trans hE7).trans hE8
          have hE48 : Extends B4 B8 := ((hE5.trans hE6).trans hE7).trans hE8
          have hE58 : Extends B5 B8 := (hE6.trans hE7).trans hE8
          let tot := m + B6.gates.length
          let pref : Fin (2 ^ (d + 2)) → Nat := fun t =>
            if ht : t.val < 2 ^ (d + 1) then
              if ht0 : t.val = 0 then posW ⟨0, Nat.two_pow_pos (d + 2)⟩
              else if ht1 : t.val = 1 then posP ⟨0, Nat.two_pow_pos d⟩
              else if hev : t.val % 2 = 0 then prefLeven ⟨t.val / 2 - 1, by dsimp [cnt]; omega⟩
              else prefLodd ⟨t.val / 2 - 1, by dsimp [cnt]; omega⟩
            else prefRfull ⟨t.val - 2 ^ (d + 1), by have := t.isLt; omega⟩
          refine ⟨B8, tot, pref, hE08, ?_, by dsimp [tot]; have := hE8.1; omega, ?_, ?_, ?_⟩
          · dsimp [cnt] at hLen4 hLen5; omega
          · rw [(hE8.2 tot (by dsimp [tot]; omega)).1]
            dsimp [B7, tot]; rw [pushOr_new_lvl]; omega
          · rw [(hE8.2 tot (by dsimp [tot]; omega)).2]
            dsimp [B7, tot]; rw [pushOr_new_supp, htotL_supp, htotR_supp]
            have hcongrR : Finset.univ.biUnion (fun s : Fin (2 ^ (d + 1)) => B5.supp (negR s)) =
                Finset.univ.biUnion (fun s : Fin (2 ^ (d + 1)) => B.supp (negR s)) :=
              Finset.biUnion_congr rfl (fun s _ => (hE05.2 _ (hneg _).1).2)
            rw [hcongrR]
            ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨s, _, hx⟩ | ⟨s, hx⟩)
              · exact ⟨⟨s.val, by have := s.isLt; omega⟩, hx⟩
              · exact ⟨⟨2 ^ (d + 1) + s.val, by have := s.isLt; omega⟩, hx⟩
            · rintro ⟨s, hx⟩
              by_cases hlt : s.val < 2 ^ (d + 1)
              · left; exact ⟨⟨s.val, hlt⟩, hlt, hx⟩
              · right
                refine ⟨⟨s.val - 2 ^ (d + 1), by have := s.isLt; omega⟩, ?_⟩
                have : (⟨2 ^ (d + 1) + (s.val - 2 ^ (d + 1)), by have := s.isLt; omega⟩ : Fin (2 ^ (d + 2))) = s :=
                  Fin.ext (by dsimp only; omega)
                dsimp [negR]; rwa [this]
          · intro t
            by_cases ht : t.val < 2 ^ (d + 1)
            · by_cases ht0 : t.val = 0
              · have hpref_eq : pref t = posW ⟨0, Nat.two_pow_pos (d + 2)⟩ := by
                  dsimp only [pref]; rw [dif_pos ht, dif_pos ht0]
                rw [hpref_eq]
                have h0 := hpos ⟨0, Nat.two_pow_pos (d + 2)⟩
                refine ⟨by have := h0.1; have := hE08.1; omega, ?_, ?_⟩
                · rw [(hE08.2 _ h0.1).1, h0.2]; omega
                · rw [(hE08.2 _ h0.1).2]
                  have hteq : t = ⟨0, Nat.two_pow_pos (d + 2)⟩ := Fin.ext ht0
                  subst hteq
                  have hemp : Finset.univ.filter (fun s : Fin (2 ^ (d + 2)) => s.val < 0) = ∅ := by ext s; simp
                  rw [hemp, Finset.biUnion_empty, Finset.empty_union]
              · by_cases ht1 : t.val = 1
                · let z0 : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
                  have hpref_eq : pref t = posP z0 := by
                    dsimp only [pref]; rw [dif_pos ht, dif_neg ht0, dif_pos ht1]
                  rw [hpref_eq]
                  have hsp := hSpPosP z0
                  have hn0 := hneg ⟨2 * z0.val, by have := z0.isLt; omega⟩
                  have hp0 := hpos ⟨2 * z0.val + 1, by have := z0.isLt; omega⟩
                  refine ⟨by have := hsp.1; have := hE28.1; omega, ?_, ?_⟩
                  · rw [(hE28.2 _ hsp.1).1, hsp.2.1]
                    dsimp only [negEv, posOd]
                    rw [(hE1.2 _ hn0.1).1, (hE1.2 _ hp0.1).1, hn0.2, hp0.2]; omega
                  · rw [(hE28.2 _ hsp.1).2, hsp.2.2]
                    dsimp only [negEv, posOd]
                    rw [(hE1.2 _ hn0.1).2, (hE1.2 _ hp0.1).2]
                    have hfilt : Finset.univ.filter (fun s : Fin (2 ^ (d + 2)) => s.val < t.val) =
                        {⟨0, Nat.two_pow_pos (d + 2)⟩} := by
                      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
                      omega
                    rw [hfilt, Finset.singleton_biUnion]
                    have heq1 : (⟨2 * z0.val, by have := z0.isLt; omega⟩ : Fin (2 ^ (d + 2))) =
                        ⟨0, Nat.two_pow_pos (d + 2)⟩ := Fin.ext rfl
                    have heq2 : (⟨2 * z0.val + 1, by have := z0.isLt; omega⟩ : Fin (2 ^ (d + 2))) =
                        t := Fin.ext (by dsimp [z0]; omega)
                    rw [heq1, heq2]
                · by_cases hev : t.val % 2 = 0
                  · simp only [pref, ht, ht0, ht1, hev, ↓reduceDIte]
                    let q : Fin cnt := ⟨t.val / 2 - 1, by dsimp [cnt]; omega⟩
                    have hsp := hSpLeven q
                    have hspU := hSpUpP ⟨q.val, by have := q.isLt; omega⟩
                    have hpq := hpos ⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩
                    refine ⟨by change prefLeven q < m + B8.gates.length; have := hsp.1; have := hE48.1; omega, ?_, ?_⟩
                    · rw [(hE48.2 _ hsp.1).1, hsp.2.1, (hE03.2 _ hpq.1).1, hpq.2]
                      have := hspU.2.1; omega
                    · rw [(hE48.2 _ hsp.1).2, hsp.2.2, hspU.2.2, (hE03.2 _ hpq.1).2]
                      have hcongr : (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                          (fun s => B2.supp (negP s)) =
                          (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                          (fun s => B.supp (negEv s) ∪ B.supp (negOd s)) :=
                        Finset.biUnion_congr rfl (fun s _ => by rw [(hE2.2 _ (hSpNegP s).1).2, (hSpNegP s).2.2])
                      rw [hcongr]
                      have heqP : (⟨2 * (q.val + 1), by have := q.isLt; dsimp [cnt] at *; omega⟩ : Fin (2 ^ (d + 2))) = t :=
                        Fin.ext (by dsimp [q]; omega)
                      rw [heqP]
                      congr 1
                      have hpe := biUnion_pair_even d (fun s : Fin (2 ^ (d + 1)) => B.supp (negW ⟨s.val, by have := s.isLt; omega⟩)) ⟨q.val, by have := q.isLt; omega⟩
                      rw [← hpe]
                      ext x
                      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                      constructor
                      · rintro ⟨s, hs, hx⟩
                        exact ⟨⟨s.val, by have := s.isLt; omega⟩, by dsimp only [q] at hs ⊢; omega, hx⟩
                      · rintro ⟨s, hs, hx⟩
                        exact ⟨⟨s.val, by omega⟩, by dsimp only [q]; omega, hx⟩
                  · simp only [pref, ht, ht0, ht1, hev, ↓reduceDIte]
                    let q : Fin cnt := ⟨t.val / 2 - 1, by dsimp [cnt]; omega⟩
                    let q1 : Fin (2 ^ d) := ⟨q.val + 1, by have := q.isLt; dsimp [cnt] at *; omega⟩
                    have hsp := hSpLodd q
                    have hspU := hSpUpP ⟨q.val, by have := q.isLt; omega⟩
                    have hspP := hSpPosP q1
                    have hnq := hneg ⟨2 * q1.val, by have := q1.isLt; omega⟩
                    have hpq := hpos ⟨2 * q1.val + 1, by have := q1.isLt; omega⟩
                    refine ⟨by change prefLodd q < m + B8.gates.length; have := hsp.1; have := hE58.1; omega, ?_, ?_⟩
                    · rw [(hE58.2 _ hsp.1).1, hsp.2.1, (hE4.2 _ hspU.1).1, (hE24.2 _ hspP.1).1, hspP.2.1]
                      dsimp only [negEv, posOd]
                      rw [(hE1.2 _ hnq.1).1, (hE1.2 _ hpq.1).1, hnq.2, hpq.2]
                      have := hspU.2.1; omega
                    · rw [(hE58.2 _ hsp.1).2, hsp.2.2, (hE4.2 _ hspU.1).2, hspU.2.2,
                        (hE24.2 _ hspP.1).2, hspP.2.2]
                      dsimp only [negEv, posOd]
                      rw [(hE1.2 _ hnq.1).2, (hE1.2 _ hpq.1).2]
                      have hcongr : (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                          (fun s => B2.supp (negP s)) =
                          (Finset.univ.filter (fun s : Fin (2 ^ d) => s.val ≤ q.val)).biUnion
                          (fun s => B.supp (negEv s) ∪ B.supp (negOd s)) :=
                        Finset.biUnion_congr rfl (fun s _ => by rw [(hE2.2 _ (hSpNegP s).1).2, (hSpNegP s).2.2])
                      rw [hcongr]
                      have hpe := biUnion_pair_even d (fun s : Fin (2 ^ (d + 1)) => B.supp (negW ⟨s.val, by have := s.isLt; omega⟩)) ⟨q.val, by have := q.isLt; omega⟩
                      rw [← hpe]
                      have heqP : (⟨2 * q1.val + 1, by have := q1.isLt; omega⟩ : Fin (2 ^ (d + 2))) = t :=
                        Fin.ext (by dsimp [q1, q]; omega)
                      rw [heqP, ← Finset.union_assoc]
                      congr 1
                      ext x
                      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                      constructor
                      · rintro (⟨s, hs, hx⟩ | hx)
                        · exact ⟨⟨s.val, by have := s.isLt; omega⟩, by dsimp only [q] at hs ⊢; omega, hx⟩
                        · exact ⟨⟨2 * q1.val, by have := q1.isLt; omega⟩, by dsimp only [q1, q]; omega, hx⟩
                      · rintro ⟨s, hs, hx⟩
                        by_cases hlt : s.val ≤ 2 * q.val + 1
                        · left; exact ⟨⟨s.val, by omega⟩, hlt, hx⟩
                        · right
                          have hseq : s = ⟨2 * q1.val, by have := q1.isLt; omega⟩ :=
                            Fin.ext (by dsimp only [q1, q] at hs hlt ⊢; omega)
                          rwa [← hseq]
            · simp only [pref, ht, ↓reduceDIte]
              let t' : Fin (2 ^ (d + 1)) := ⟨t.val - 2 ^ (d + 1), by have := t.isLt; omega⟩
              have hsp := hSpRfull t'
              have hspR := hSpR t'
              refine ⟨hsp.1, ?_, ?_⟩
              · rw [hsp.2.1, (hE7.2 _ htotL_lt).1, (hE7.2 _ hspR.1).1]
                have := hspR.2.1; omega
              · rw [hsp.2.2, (hE7.2 _ htotL_lt).2, htotL_supp, (hE7.2 _ hspR.1).2, hspR.2.2]
                have hcongrR : (Finset.univ.filter (fun s : Fin (2 ^ (d + 1)) => s.val < t'.val)).biUnion
                    (fun s => B5.supp (negR s)) =
                    (Finset.univ.filter (fun s : Fin (2 ^ (d + 1)) => s.val < t'.val)).biUnion
                    (fun s => B.supp (negR s)) :=
                  Finset.biUnion_congr rfl (fun s _ => (hE05.2 _ (hneg _).1).2)
                rw [hcongrR, (hE05.2 _ (hpos _).1).2, ← Finset.union_assoc]
                have heqP : (⟨2 ^ (d + 1) + t'.val, by have := t'.isLt; omega⟩ : Fin (2 ^ (d + 2))) = t :=
                  Fin.ext (by dsimp [t']; omega)
                rw [heqP]
                congr 1
                ext x
                simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨s, _, hx⟩ | ⟨s, hs, hx⟩)
                  · exact ⟨⟨s.val, by have := s.isLt; omega⟩, by have := s.isLt; dsimp only; omega, hx⟩
                  · exact ⟨⟨2 ^ (d + 1) + s.val, by have := s.isLt; omega⟩, by dsimp only [t'] at hs ⊢; omega, hx⟩
                · rintro ⟨s, hs, hx⟩
                  by_cases hlt : s.val < 2 ^ (d + 1)
                  · left; exact ⟨⟨s.val, hlt⟩, hlt, hx⟩
                  · right
                    refine ⟨⟨s.val - 2 ^ (d + 1), by have := s.isLt; omega⟩, by dsimp [t']; omega, ?_⟩
                    have : (⟨2 ^ (d + 1) + (s.val - 2 ^ (d + 1)), by have := s.isLt; omega⟩ : Fin (2 ^ (d + 2))) = s :=
                      Fin.ext (by dsimp only; omega)
                    dsimp [negR]; rwa [this]

private lemma dyadic_partition (k a : Nat) :
    ∃ c : Fin k → Nat,
      (∀ s : Fin k, a ≤ c s * 2 ^ s.val ∧ (c s + 1) * 2 ^ s.val ≤ a + 2 ^ k - 1) ∧
      ∀ u : Nat, (a ≤ u ∧ u < a + 2 ^ k - 1) ↔
        ∃ s : Fin k, c s * 2 ^ s.val ≤ u ∧ u < (c s + 1) * 2 ^ s.val := by
  induction k generalizing a with
  | zero =>
      refine ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun u => ?_⟩
      simp only [Nat.pow_zero, Nat.add_sub_cancel, IsEmpty.exists_iff, iff_false]
      omega
  | succ k ih =>
      by_cases hev : a % 2 = 0
      · rcases ih (a / 2) with ⟨c', hc'b, hc'cov⟩
        let c : Fin (k + 1) → Nat := fun s =>
          if hs : s.val = 0 then a + 2 ^ (k + 1) - 2 else c' ⟨s.val - 1, by have := s.isLt; omega⟩
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        refine ⟨c, ?_, ?_⟩
        · intro s
          by_cases hs : s.val = 0
          · simp only [c, hs, ↓reduceDIte, Nat.pow_zero, mul_one]; omega
          · simp only [c, hs, ↓reduceDIte]
            let s' : Fin k := ⟨s.val - 1, by have := s.isLt; omega⟩
            have hb := hc'b s'
            have hps : 2 ^ s.val = 2 * 2 ^ s'.val := by
              have heq : s.val = s'.val + 1 := by dsimp [s']; omega
              (conv_lhs => rw [heq, Nat.pow_succ]); ring
            have hm1 : c' s' * (2 * 2 ^ s'.val) = 2 * (c' s' * 2 ^ s'.val) := by ring
            have hm2 : (c' s' + 1) * (2 * 2 ^ s'.val) = 2 * ((c' s' + 1) * 2 ^ s'.val) := by ring
            change a ≤ c' s' * 2 ^ s.val ∧ (c' s' + 1) * 2 ^ s.val ≤ a + 2 ^ (k + 1) - 1
            rw [hps, hm1, hm2]
            constructor <;> omega
        · intro u
          constructor
          · intro ⟨hlo, hhi⟩
            by_cases hlast : u = a + 2 ^ (k + 1) - 2
            · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
              · simp only [c, ↓reduceDIte, Nat.pow_zero, mul_one]; omega
              · simp only [c, ↓reduceDIte, Nat.pow_zero, mul_one]; omega
            · have hu2 : a / 2 ≤ u / 2 ∧ u / 2 < a / 2 + 2 ^ k - 1 := by omega
              rcases (hc'cov (u / 2)).mp hu2 with ⟨s', hs'1, hs'2⟩
              refine ⟨⟨s'.val + 1, by omega⟩, ?_, ?_⟩
              · simp only [c, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
                have hps : 2 ^ (s'.val + 1) = 2 * 2 ^ s'.val := by rw [Nat.pow_succ]; ring
                have hm1 : c' s' * (2 * 2 ^ s'.val) = 2 * (c' s' * 2 ^ s'.val) := by ring
                rw [hps, hm1]; omega
              · simp only [c, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
                have hps : 2 ^ (s'.val + 1) = 2 * 2 ^ s'.val := by rw [Nat.pow_succ]; ring
                have hm2 : (c' s' + 1) * (2 * 2 ^ s'.val) = 2 * ((c' s' + 1) * 2 ^ s'.val) := by ring
                rw [hps, hm2]; omega
          · rintro ⟨s, hs1, hs2⟩
            by_cases hs : s.val = 0
            · simp only [c, hs, ↓reduceDIte, Nat.pow_zero, mul_one] at hs1 hs2
              omega
            · simp only [c, hs, ↓reduceDIte] at hs1 hs2
              let s' : Fin k := ⟨s.val - 1, by have := s.isLt; omega⟩
              have hbi := hc'b s'
              have hps : 2 ^ s.val = 2 * 2 ^ s'.val := by
                have heq : s.val = s'.val + 1 := by dsimp [s']; omega
                (conv_lhs => rw [heq, Nat.pow_succ]); ring
              have hm1 : c' s' * (2 * 2 ^ s'.val) = 2 * (c' s' * 2 ^ s'.val) := by ring
              have hm2 : (c' s' + 1) * (2 * 2 ^ s'.val) = 2 * ((c' s' + 1) * 2 ^ s'.val) := by ring
              change c' s' * 2 ^ s.val ≤ u at hs1
              change u < (c' s' + 1) * 2 ^ s.val at hs2
              rw [hps, hm1] at hs1
              rw [hps, hm2] at hs2
              omega
      · rcases ih (a / 2 + 1) with ⟨c', hc'b, hc'cov⟩
        let c : Fin (k + 1) → Nat := fun s =>
          if hs : s.val = 0 then a else c' ⟨s.val - 1, by have := s.isLt; omega⟩
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        refine ⟨c, ?_, ?_⟩
        · intro s
          by_cases hs : s.val = 0
          · simp only [c, hs, ↓reduceDIte, Nat.pow_zero, mul_one]; omega
          · simp only [c, hs, ↓reduceDIte]
            let s' : Fin k := ⟨s.val - 1, by have := s.isLt; omega⟩
            have hb := hc'b s'
            have hps : 2 ^ s.val = 2 * 2 ^ s'.val := by
              have heq : s.val = s'.val + 1 := by dsimp [s']; omega
              (conv_lhs => rw [heq, Nat.pow_succ]); ring
            have hm1 : c' s' * (2 * 2 ^ s'.val) = 2 * (c' s' * 2 ^ s'.val) := by ring
            have hm2 : (c' s' + 1) * (2 * 2 ^ s'.val) = 2 * ((c' s' + 1) * 2 ^ s'.val) := by ring
            change a ≤ c' s' * 2 ^ s.val ∧ (c' s' + 1) * 2 ^ s.val ≤ a + 2 ^ (k + 1) - 1
            rw [hps, hm1, hm2]
            constructor <;> omega
        · intro u
          constructor
          · intro ⟨hlo, hhi⟩
            by_cases hfirst : u = a
            · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
              · simp only [c, ↓reduceDIte, Nat.pow_zero, mul_one]; omega
              · simp only [c, ↓reduceDIte, Nat.pow_zero, mul_one]; omega
            · have hu2 : a / 2 + 1 ≤ u / 2 ∧ u / 2 < a / 2 + 1 + 2 ^ k - 1 := by omega
              rcases (hc'cov (u / 2)).mp hu2 with ⟨s', hs'1, hs'2⟩
              refine ⟨⟨s'.val + 1, by omega⟩, ?_, ?_⟩
              · simp only [c, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
                have hps : 2 ^ (s'.val + 1) = 2 * 2 ^ s'.val := by rw [Nat.pow_succ]; ring
                have hm1 : c' s' * (2 * 2 ^ s'.val) = 2 * (c' s' * 2 ^ s'.val) := by ring
                rw [hps, hm1]; omega
              · simp only [c, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
                have hps : 2 ^ (s'.val + 1) = 2 * 2 ^ s'.val := by rw [Nat.pow_succ]; ring
                have hm2 : (c' s' + 1) * (2 * 2 ^ s'.val) = 2 * ((c' s' + 1) * 2 ^ s'.val) := by ring
                rw [hps, hm2]; omega
          · rintro ⟨s, hs1, hs2⟩
            by_cases hs : s.val = 0
            · simp only [c, hs, ↓reduceDIte, Nat.pow_zero, mul_one] at hs1 hs2
              omega
            · simp only [c, hs, ↓reduceDIte] at hs1 hs2
              let s' : Fin k := ⟨s.val - 1, by have := s.isLt; omega⟩
              have hbi := hc'b s'
              have hps : 2 ^ s.val = 2 * 2 ^ s'.val := by
                have heq : s.val = s'.val + 1 := by dsimp [s']; omega
                (conv_lhs => rw [heq, Nat.pow_succ]); ring
              have hm1 : c' s' * (2 * 2 ^ s'.val) = 2 * (c' s' * 2 ^ s'.val) := by ring
              have hm2 : (c' s' + 1) * (2 * 2 ^ s'.val) = 2 * ((c' s' + 1) * 2 ^ s'.val) := by ring
              change c' s' * 2 ^ s.val ≤ u at hs1
              change u < (c' s' + 1) * 2 ^ s.val at hs2
              rw [hps, hm1] at hs1
              rw [hps, hm2] at hs2
              omega

private lemma build_blocks {n h r g : Nat} (hn : 1 ≤ n) (hr : r ≤ h)
    (hg_pos : 1 ≤ g) (hg_cov : n ≤ g * 2 ^ r) (hg_min : (g - 1) * 2 ^ r < n) :
    ∀ mblk : Nat, mblk ≤ g →
      ∃ (B : Built (2 * n) h) (T : Fin mblk → Nat)
        (P : ∀ i : Fin n, i.val < mblk * 2 ^ r → Nat),
        B.gates.length ≤ mblk * (5 * 2 ^ r) ∧
        (∀ q : Fin mblk,
          T q < 2 * n + B.gates.length ∧
          B.lvl (T q) ≤ r ∧
          B.supp (T q) =
            (Finset.univ.filter (fun j : Fin n => j.val / 2 ^ r = q.val)).image
              (fun j : Fin n => ⟨2 * j.val, by omega⟩)) ∧
        (∀ (i : Fin n) (hi : i.val < mblk * 2 ^ r),
          P i hi < 2 * n + B.gates.length ∧
          B.lvl (P i hi) ≤ r ∧
          B.supp (P i hi) =
            targetSupp n i (Finset.univ.filter (fun j : Fin n =>
              j.val / 2 ^ r = i.val / 2 ^ r ∧ j.val ≤ i.val))) := by
  intro mblk
  induction mblk with
  | zero =>
      intro _
      exact ⟨Built.init (2 * n) h, fun q => Fin.elim0 q, fun _ hi => by omega,
        by simp [Built.init], fun q => Fin.elim0 q, fun _ hi => by omega⟩
  | succ m1 ih =>
      intro hm1_le
      rcases ih (by omega) with ⟨B1, T1, P1, hSz1, hSpT1, hSpP1⟩
      have hb_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hstart_lt : m1 * 2 ^ r < n := by
        have hle : m1 ≤ g - 1 := by omega
        calc m1 * 2 ^ r ≤ (g - 1) * 2 ^ r := Nat.mul_le_mul_right _ hle
          _ < n := hg_min
      let lastIdx : Nat := min (n - 1) (m1 * 2 ^ r + 2 ^ r - 1)
      have hlast_lt : lastIdx < n := by dsimp [lastIdx]; omega
      have hlast_ge : m1 * 2 ^ r ≤ lastIdx := by dsimp [lastIdx]; omega
      have hlast_div : lastIdx / 2 ^ r = m1 := by
        have hlt : lastIdx < (m1 + 1) * 2 ^ r := by
          dsimp [lastIdx]; rw [Nat.succ_mul]; omega
        exact Nat.div_eq_of_lt_le hlast_ge hlt
      let negW : Fin (2 ^ r) → Nat := fun t =>
        if m1 * 2 ^ r + t.val < n then 2 * (m1 * 2 ^ r + t.val) else 2 * lastIdx
      let posW : Fin (2 ^ r) → Nat := fun t =>
        if m1 * 2 ^ r + t.val < n then 2 * (m1 * 2 ^ r + t.val) + 1 else 2 * lastIdx
      have hneg_lt : ∀ t : Fin (2 ^ r), negW t < 2 * n := by
        intro t; dsimp [negW]; split_ifs <;> omega
      have hpos_lt : ∀ t : Fin (2 ^ r), posW t < 2 * n := by
        intro t; dsimp [posW]; split_ifs <;> omega
      have hB1_in_supp : ∀ w : Nat, ∀ hw : w < 2 * n, B1.supp w = {⟨w, hw⟩} := by
        intro w hw
        ext l
        have h1 := B1.hEval w (by omega) l
        have h2 : (({ gates := B1.gates, output := 0 } : Circuit).wires (unitVec (2 * n) l)).getD w false =
            (unitVec (2 * n) l).getD w false :=
          wires_prefix_getD B1.gates (unitVec (2 * n) l) w (by rw [unitVec_length]; exact hw)
        rw [h2, unitVec_getD (2 * n) l w hw] at h1
        simp only [Finset.mem_singleton]
        constructor
        · intro hl
          have htrue : decide (w = l.val) = true := by rw [h1, decide_eq_true_eq]; exact hl
          exact Fin.ext (decide_eq_true_eq.mp htrue).symm
        · intro hlw
          have htrue : decide (l ∈ B1.supp w) = true := by rw [← h1, hlw]; simp
          exact decide_eq_true_eq.mp htrue
      rcases build_SP0 r hr B1 negW posW
        (fun t => ⟨by have := hneg_lt t; omega, B1.hLvl0 _ (hneg_lt t)⟩)
        (fun t => ⟨by have := hpos_lt t; omega, B1.hLvl0 _ (hpos_lt t)⟩) with
        ⟨B2, totNew, prefNew, hE2, hSz2, htot_lt, htot_lvl, htot_supp, hSpPref⟩
      let T2 : Fin (m1 + 1) → Nat := fun q =>
        if hq : q.val < m1 then T1 ⟨q.val, hq⟩ else totNew
      let P2 : ∀ i : Fin n, i.val < (m1 + 1) * 2 ^ r → Nat := fun i hi =>
        if h1 : i.val < m1 * 2 ^ r then P1 i h1
        else prefNew ⟨i.val - m1 * 2 ^ r, by rw [Nat.succ_mul] at hi; omega⟩
      refine ⟨B2, T2, P2, ?_, ?_, ?_⟩
      · have hsm : (m1 + 1) * (5 * 2 ^ r) = m1 * (5 * 2 ^ r) + 5 * 2 ^ r := Nat.succ_mul m1 (5 * 2 ^ r)
        omega
      · intro q
        by_cases hq : q.val < m1
        · simp only [T2, hq, ↓reduceDIte]
          have hsp := hSpT1 ⟨q.val, hq⟩
          refine ⟨by have := hE2.1; omega, ?_, ?_⟩
          · rw [(hE2.2 _ hsp.1).1]; exact hsp.2.1
          · rw [(hE2.2 _ hsp.1).2]; exact hsp.2.2
        · have hqeq : q.val = m1 := by have := q.isLt; omega
          simp only [T2, hq, ↓reduceDIte]
          refine ⟨htot_lt, htot_lvl, ?_⟩
          rw [htot_supp, hqeq]
          ext l
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter]
          constructor
          · rintro ⟨s, hx⟩
            rw [hB1_in_supp (negW s) (hneg_lt s), Finset.mem_singleton] at hx
            dsimp [negW] at hx
            by_cases hsn : m1 * 2 ^ r + s.val < n
            · simp only [hsn, ↓reduceIte] at hx
              refine ⟨⟨m1 * 2 ^ r + s.val, hsn⟩, ?_, hx.symm⟩
              have hlt : m1 * 2 ^ r + s.val < (m1 + 1) * 2 ^ r := by
                have := s.isLt; rw [Nat.succ_mul]; omega
              exact Nat.div_eq_of_lt_le (by dsimp only; omega) (by dsimp only; exact hlt)
            · simp only [hsn, ↓reduceIte] at hx
              exact ⟨⟨lastIdx, hlast_lt⟩, hlast_div, hx.symm⟩
          · rintro ⟨j, hjdiv, hlj⟩
            have hjlo : m1 * 2 ^ r ≤ j.val := by
              have h1 := Nat.div_mul_le_self j.val (2 ^ r)
              rw [hjdiv] at h1; exact h1
            have hjhi : j.val < (m1 + 1) * 2 ^ r := by
              have h1 := Nat.lt_div_mul_add (a := j.val) (b := 2 ^ r) (by omega)
              rw [hjdiv] at h1; rw [Nat.succ_mul]; omega
            let s : Fin (2 ^ r) := ⟨j.val - m1 * 2 ^ r, by rw [Nat.succ_mul] at hjhi; omega⟩
            refine ⟨s, ?_⟩
            rw [hB1_in_supp (negW s) (hneg_lt s), Finset.mem_singleton]
            apply Fin.ext
            have hsn : m1 * 2 ^ r + s.val < n := by dsimp [s]; have := j.isLt; omega
            dsimp [negW]
            simp only [hsn, ↓reduceIte]
            have hv := congrArg Fin.val hlj
            dsimp only at hv; dsimp [s]; omega
      · intro i hi
        by_cases h1 : i.val < m1 * 2 ^ r
        · simp only [P2, h1, ↓reduceDIte]
          have hsp := hSpP1 i h1
          refine ⟨by have := hE2.1; omega, ?_, ?_⟩
          · rw [(hE2.2 _ hsp.1).1]; exact hsp.2.1
          · rw [(hE2.2 _ hsp.1).2]; exact hsp.2.2
        · simp only [P2, h1, ↓reduceDIte]
          let t : Fin (2 ^ r) := ⟨i.val - m1 * 2 ^ r, by rw [Nat.succ_mul] at hi; omega⟩
          have hsp := hSpPref t
          refine ⟨hsp.1, hsp.2.1, ?_⟩
          rw [hsp.2.2]
          have hi_div : i.val / 2 ^ r = m1 := Nat.div_eq_of_lt_le (by omega) hi
          ext l
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            targetSupp, Finset.mem_image]
          constructor
          · rintro (⟨s, hs, hx⟩ | hx)
            · rw [hB1_in_supp (negW s) (hneg_lt s), Finset.mem_singleton] at hx
              have hsn : m1 * 2 ^ r + s.val < n := by dsimp [t] at hs; have := i.isLt; omega
              dsimp [negW] at hx
              simp only [hsn, ↓reduceIte] at hx
              let j : Fin n := ⟨m1 * 2 ^ r + s.val, hsn⟩
              have hjne : j ≠ i := by intro heq; have := congrArg Fin.val heq; dsimp [j, t] at this hs; omega
              refine ⟨j, ⟨?_, by dsimp [j, t] at hs ⊢; omega⟩, ?_⟩
              · rw [hi_div]
                have hlt : j.val < (m1 + 1) * 2 ^ r := by dsimp [j]; have := s.isLt; rw [Nat.succ_mul]; omega
                exact Nat.div_eq_of_lt_le (by dsimp [j]; omega) hlt
              · apply Fin.ext
                simp only [hjne, ↓reduceIte, Nat.add_zero]
                have hv := congrArg Fin.val hx; dsimp only at hv; dsimp [j]; omega
            · rw [hB1_in_supp (posW t) (hpos_lt t), Finset.mem_singleton] at hx
              have htn : m1 * 2 ^ r + t.val < n := by dsimp [t]; have := i.isLt; omega
              dsimp [posW] at hx
              simp only [htn, ↓reduceIte] at hx
              refine ⟨i, ⟨rfl, le_refl _⟩, ?_⟩
              apply Fin.ext
              simp only [↓reduceIte]
              have hv := congrArg Fin.val hx; dsimp only at hv; dsimp [t] at hv; omega
          · rintro ⟨j, ⟨hjdiv, hjle⟩, hlj⟩
            by_cases hji : j = i
            · subst hji
              right
              rw [hB1_in_supp (posW t) (hpos_lt t), Finset.mem_singleton]
              have htn : m1 * 2 ^ r + t.val < n := by dsimp [t]; have := j.isLt; omega
              dsimp [posW]
              simp only [htn, ↓reduceIte]
              apply Fin.ext
              have hv := congrArg Fin.val hlj; simp only [↓reduceIte] at hv; dsimp [t]; omega
            · left
              rw [hi_div] at hjdiv
              have hjlo : m1 * 2 ^ r ≤ j.val := by
                have h2 := Nat.div_mul_le_self j.val (2 ^ r); rw [hjdiv] at h2; exact h2
              have hjlt : j.val < i.val := by
                have : j.val ≠ i.val := fun heq => hji (Fin.ext heq)
                omega
              let s : Fin (2 ^ r) := ⟨j.val - m1 * 2 ^ r, by rw [Nat.succ_mul] at hi; omega⟩
              refine ⟨s, by dsimp [s, t]; omega, ?_⟩
              rw [hB1_in_supp (negW s) (hneg_lt s), Finset.mem_singleton]
              have hsn : m1 * 2 ^ r + s.val < n := by dsimp [s]; have := j.isLt; omega
              dsimp [negW]
              simp only [hsn, ↓reduceIte]
              apply Fin.ext
              have hv := congrArg Fin.val hlj; simp only [hji, ↓reduceIte, Nat.add_zero] at hv; dsimp [s]; omega

private lemma build_dyadic {m H r k g : Nat} (hg_pos : 1 ≤ g) (hhr : r + k ≤ H)
    (B0 : Built m H) (T : Fin g → Nat)
    (hT : ∀ q : Fin g, T q < m + B0.gates.length ∧ B0.lvl (T q) ≤ r) :
    ∀ smax : Nat, smax < k →
      ∃ (B : Built m H) (D : ∀ s : Fin (smax + 1), Fin (3 * 2 ^ (k - s.val)) → Nat),
        Extends B0 B ∧
        B.gates.length + 3 * 2 ^ (k - smax) ≤ B0.gates.length + 3 * 2 ^ k ∧
        ∀ (s : Fin (smax + 1)) (c : Fin (3 * 2 ^ (k - s.val))),
          D s c < m + B.gates.length ∧
          B.lvl (D s c) ≤ r + s.val ∧
          B.supp (D s c) =
            (Finset.Ico (c.val * 2 ^ s.val) ((c.val + 1) * 2 ^ s.val)).biUnion
              (fun u => B0.supp (T ⟨u % g, Nat.mod_lt u (by omega)⟩)) := by
  intro smax
  induction smax with
  | zero =>
      intro _
      let D0 : ∀ s : Fin 1, Fin (3 * 2 ^ (k - s.val)) → Nat := fun _ c =>
        T ⟨c.val % g, Nat.mod_lt c.val (by omega)⟩
      refine ⟨B0, D0, Extends.refl B0, by simp, ?_⟩
      intro s c
      have hs0 : s.val = 0 := by have := s.isLt; omega
      have hq := hT ⟨c.val % g, Nat.mod_lt c.val (by omega)⟩
      refine ⟨hq.1, by dsimp only [D0]; have := hq.2; omega, ?_⟩
      have hpow0 : 2 ^ s.val = 1 := by rw [hs0, Nat.pow_zero]
      rw [hpow0, mul_one, mul_one]
      have hIco : Finset.Ico c.val (c.val + 1) = {c.val} := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco, Finset.singleton_biUnion]
  | succ s1 ih =>
      intro hs1_lt
      rcases ih (by omega) with ⟨B1, D1, hE1, hSz1, hSp1⟩
      let N := 3 * 2 ^ (k - (s1 + 1))
      have h2N : 2 * N = 3 * 2 ^ (k - s1) := by
        dsimp [N]
        have heq : k - s1 = (k - (s1 + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; ring
      let s1f : Fin (s1 + 1) := ⟨s1, by omega⟩
      let u : Fin N → Nat := fun c => D1 s1f ⟨2 * c.val, by dsimp only [s1f]; rw [← h2N]; have := c.isLt; omega⟩
      let v : Fin N → Nat := fun c => D1 s1f ⟨2 * c.val + 1, by dsimp only [s1f]; rw [← h2N]; have := c.isLt; omega⟩
      rcases pushOrArray N B1 u v
        (fun c => by
          have hsp := hSp1 s1f ⟨2 * c.val, by dsimp only [s1f]; rw [← h2N]; have := c.isLt; omega⟩
          exact ⟨hsp.1, by have := hsp.2.1; dsimp [u, s1f] at *; omega⟩)
        (fun c => by
          have hsp := hSp1 s1f ⟨2 * c.val + 1, by dsimp only [s1f]; rw [← h2N]; have := c.isLt; omega⟩
          exact ⟨hsp.1, by have := hsp.2.1; dsimp [v, s1f] at *; omega⟩) with
        ⟨B2, Dnew, hE2, hLen2, hSpNew⟩
      let D2 : ∀ s : Fin (s1 + 2), Fin (3 * 2 ^ (k - s.val)) → Nat := fun s c =>
        if hs : s.val < s1 + 1 then D1 ⟨s.val, hs⟩ c
        else Dnew ⟨c.val, by
          have hseq : s.val = s1 + 1 := by have := s.isLt; omega
          have hclt := c.isLt
          have hNeq : 3 * 2 ^ (k - s.val) = N := by dsimp [N]; rw [hseq]
          omega⟩
      refine ⟨B2, D2, hE1.trans hE2, ?_, ?_⟩
      · dsimp [N] at hLen2 h2N; omega
      · intro s c
        by_cases hs : s.val < s1 + 1
        · simp only [D2, hs, ↓reduceDIte]
          have hsp := hSp1 ⟨s.val, hs⟩ c
          refine ⟨by have := hE2.1; omega, ?_, ?_⟩
          · rw [(hE2.2 _ hsp.1).1]; exact hsp.2.1
          · rw [(hE2.2 _ hsp.1).2]; exact hsp.2.2
        · have hseq : s.val = s1 + 1 := by have := s.isLt; omega
          simp only [D2, hs, ↓reduceDIte]
          have hNeq : 3 * 2 ^ (k - s.val) = N := by dsimp [N]; rw [hseq]
          let c' : Fin N := ⟨c.val, by have := c.isLt; omega⟩
          have hsp := hSpNew c'
          have hspU := hSp1 s1f ⟨2 * c'.val, by dsimp only [s1f]; rw [← h2N]; have := c'.isLt; omega⟩
          have hspV := hSp1 s1f ⟨2 * c'.val + 1, by dsimp only [s1f]; rw [← h2N]; have := c'.isLt; omega⟩
          refine ⟨hsp.1, ?_, ?_⟩
          · rw [hsp.2.1]; have := hspU.2.1; have := hspV.2.1; dsimp only [u, v, s1f] at *; omega
          · rw [hsp.2.2]; dsimp only [u, v]; rw [hspU.2.2, hspV.2.2]
            have hps : 2 ^ s.val = 2 * 2 ^ s1 := by rw [hseq, Nat.pow_succ]; ring
            have hlo_eq : c.val * (2 * 2 ^ s1) = 2 * c.val * 2 ^ s1 := by ring
            have hhi_eq : (c.val + 1) * (2 * 2 ^ s1) = (2 * c.val + 1 + 1) * 2 ^ s1 := by ring
            have hmid_le : 2 * c.val * 2 ^ s1 ≤ (2 * c.val + 1) * 2 ^ s1 :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            have hmid_le2 : (2 * c.val + 1) * 2 ^ s1 ≤ (2 * c.val + 1 + 1) * 2 ^ s1 :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, s1f, c']
            rw [hps]
            constructor
            · rintro (⟨w, ⟨h1, h2⟩, hx⟩ | ⟨w, ⟨h1, h2⟩, hx⟩)
              · exact ⟨w, ⟨by rw [hlo_eq]; exact h1, by rw [hhi_eq]; exact lt_of_lt_of_le h2 hmid_le2⟩, hx⟩
              · exact ⟨w, ⟨by rw [hlo_eq]; exact le_trans hmid_le h1, by rw [hhi_eq]; exact h2⟩, hx⟩
            · rintro ⟨w, ⟨h1, h2⟩, hx⟩
              by_cases hmid : w < (2 * c.val + 1) * 2 ^ s1
              · left; exact ⟨w, ⟨by rw [← hlo_eq]; exact h1, hmid⟩, hx⟩
              · right; exact ⟨w, ⟨Nat.le_of_not_lt hmid, by rw [← hhi_eq]; exact h2⟩, hx⟩

private lemma build_append_levels {m H n r k : Nat} (hhr : r + k ≤ H)
    (B0 : Built m H)
    (P0 : Fin n → Nat) (hP0 : ∀ i : Fin n, P0 i < m + B0.gates.length ∧ B0.lvl (P0 i) ≤ r)
    (W : Fin n → Fin k → Nat)
    (hW : ∀ i : Fin n, ∀ s : Fin k, W i s < m + B0.gates.length ∧ B0.lvl (W i s) ≤ r + s.val) :
    ∀ t : Nat, t ≤ k →
      ∃ (B : Built m H) (out : Fin n → Nat),
        Extends B0 B ∧
        B.gates.length = B0.gates.length + n * t ∧
        ∀ i : Fin n,
          out i < m + B.gates.length ∧
          B.lvl (out i) ≤ r + t ∧
          B.supp (out i) =
            B0.supp (P0 i) ∪
            (Finset.univ.filter (fun s : Fin k => s.val < t)).biUnion (fun s => B0.supp (W i s)) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨B0, P0, Extends.refl B0, by ring, fun i => ⟨(hP0 i).1, (hP0 i).2, ?_⟩⟩
      have hemp : Finset.univ.filter (fun s : Fin k => s.val < 0) = ∅ := by ext s; simp
      rw [hemp, Finset.biUnion_empty, Finset.union_empty]
  | succ t1 ih =>
      intro ht1_le
      rcases ih (by omega) with ⟨B1, out1, hE1, hLen1, hSp1⟩
      let st1 : Fin k := ⟨t1, by omega⟩
      rcases pushOrArray n B1 out1 (fun i => W i st1)
        (fun i => ⟨(hSp1 i).1, by have := (hSp1 i).2.1; omega⟩)
        (fun i => ⟨by have := (hW i st1).1; have := hE1.1; omega, by
          rw [(hE1.2 _ (hW i st1).1).1]; have := (hW i st1).2; dsimp [st1] at *; omega⟩) with
        ⟨B2, out2, hE2, hLen2, hSp2⟩
      refine ⟨B2, out2, hE1.trans hE2, ?_, ?_⟩
      · rw [hLen2, hLen1]; ring
      · intro i
        have hsp := hSp2 i
        have hsp1 := hSp1 i
        have hwi := hW i st1
        refine ⟨hsp.1, ?_, ?_⟩
        · rw [hsp.2.1, (hE1.2 _ hwi.1).1]
          have := hsp1.2.1; have := hwi.2; dsimp [st1] at *; omega
        · rw [hsp.2.2, hsp1.2.2, (hE1.2 _ hwi.1).2, Finset.union_assoc]
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨s, hs, hx⟩ | hx)
            · exact ⟨s, by omega, hx⟩
            · exact ⟨st1, by dsimp [st1]; omega, hx⟩
          · rintro ⟨s, hs, hx⟩
            by_cases hlt : s.val < t1
            · left; exact ⟨s, hlt, hx⟩
            · right
              have hseq : s = st1 := Fin.ext (by dsimp [st1]; omega)
              rwa [← hseq]

private lemma cyclic_gap (g qi qz k : Nat) (hqi : qi < g) (hqz : qz < g)
    (hne : qi ≠ qz) (hg : g ≤ 2 ^ (k + 1) - 1) :
    (∃ d, 1 ≤ d ∧ d < 2 ^ k ∧ qz = (qi + d) % g) ∨
    (∃ d, 1 ≤ d ∧ d < 2 ^ k ∧ qi = (qz + d) % g) := by
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hlt : qi < qz
  · by_cases hd : qz - qi < 2 ^ k
    · left; refine ⟨qz - qi, by omega, hd, ?_⟩
      have : qi + (qz - qi) = qz := by omega
      rw [this, Nat.mod_eq_of_lt hqz]
    · right; refine ⟨qi + g - qz, by omega, by omega, ?_⟩
      have : qz + (qi + g - qz) = qi + g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hqi]
  · by_cases hd : qi - qz < 2 ^ k
    · right; refine ⟨qi - qz, by omega, hd, ?_⟩
      have : qz + (qi - qz) = qi := by omega
      rw [this, Nat.mod_eq_of_lt hqi]
    · left; refine ⟨qz + g - qi, by omega, by omega, ?_⟩
      have : qi + (qz + g - qi) = qz + g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hqz]

private lemma upper_bound {n h r : Nat} (hn3 : 3 ≤ n) (hh : 2 ≤ h)
    (hlo : 2 ^ h ≤ n) (hhi : n < 2 ^ (h + 1))
    (hrlo : 2 ^ r ≤ 2 ^ (h + 1) - n) :
    ∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit),
      M false = M true ∧ Fits n M ∧ Makes n M C ∧ Shallow n C h ∧
      C.size ≤ n * (h - r) + 16 * n := by
  have hr_le_h : r ≤ h := by
    by_contra hgt
    have h1 : 2 ^ (h + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let b := 2 ^ r
  let k := h - r
  have hb_pos : 1 ≤ b := Nat.one_le_two_pow
  have hhr : r + k = h := by dsimp [k]; omega
  have h2h : 2 ^ h = 2 ^ k * b := by
    dsimp [b]; rw [← Nat.pow_add]; congr 1; omega
  have h2h1 : 2 ^ (h + 1) = 2 ^ (k + 1) * b := by
    dsimp [b]; rw [← Nat.pow_add]; congr 1; omega
  let g := (n + b - 1) / b
  have hg_pos : 1 ≤ g := by
    dsimp [g]
    have h1 : b ≤ n + b - 1 := by omega
    have h2 := Nat.div_le_div_right (c := b) h1
    rw [Nat.div_self (by omega)] at h2
    exact h2
  have hg_cov : n ≤ g * b := by
    dsimp [g]
    have h1 := Nat.div_add_mod (n + b - 1) b
    have h2 : (n + b - 1) % b < b := Nat.mod_lt _ (by omega)
    have h3 : (n + b - 1) / b * b = b * ((n + b - 1) / b) := Nat.mul_comm _ _
    omega
  have hg_min : (g - 1) * b < n := by
    have h1 : b * ((n + b - 1) / b) ≤ n + b - 1 := Nat.mul_div_le (n + b - 1) b
    have h2 : (g - 1) * b + b = g * b := by
      have : g = (g - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.succ_mul]
    have h3 : g * b = b * ((n + b - 1) / b) := by dsimp [g]; exact Nat.mul_comm _ _
    omega
  have hg_le_n : g ≤ n := by
    have : (g - 1) * 1 ≤ (g - 1) * b := Nat.mul_le_mul_left _ hb_pos
    omega
  have hg_ge_2k : 2 ^ k ≤ g := by
    by_contra hlt
    have h1 : g * b ≤ (2 ^ k - 1) * b := Nat.mul_le_mul_right b (by omega)
    have h2 : (2 ^ k - 1) * b + b = 2 ^ k * b := by
      have : 2 ^ k = (2 ^ k - 1) + 1 := by have := Nat.one_le_two_pow (n := k); omega
      conv_rhs => rw [this, Nat.succ_mul]
    omega
  have hg_le_2k1 : g ≤ 2 ^ (k + 1) - 1 := by
    have hn_le : n ≤ (2 ^ (k + 1) - 1) * b := by
      have h1 : (2 ^ (k + 1) - 1) * b + b = 2 ^ (k + 1) * b := by
        have : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by have := Nat.one_le_two_pow (n := k + 1); omega
        conv_rhs => rw [this, Nat.succ_mul]
      omega
    have hnum : n + b - 1 < 2 ^ (k + 1) * b := by
      have h1 : (2 ^ (k + 1) - 1) * b + b = 2 ^ (k + 1) * b := by
        have : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by have := Nat.one_le_two_pow (n := k + 1); omega
        conv_rhs => rw [this, Nat.succ_mul]
      omega
    have hlt : g < 2 ^ (k + 1) := by
      dsimp [g]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hnum)
    omega
  have hgb_lt : g * b < 2 * n := by
    have h2 : (g - 1) * b + b = g * b := by
      have : g = (g - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.succ_mul]
    have hb_le_n : b ≤ n := by
      have : b ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hr_le_h
      omega
    omega
  classical
  let M0 : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun j : Fin n =>
      (j.val / b = i.val / b ∧ j.val ≤ i.val) ∨
      ∃ d : Nat, 1 ≤ d ∧ d < 2 ^ k ∧ j.val / b = (i.val / b + d) % g)
  let M : Bool → Fin n → Finset (Fin n) := fun _ => M0
  have hfits : Fits n M := by
    intro i z hne
    rw [fits_iff_or M i z hne]
    have hi_self : i ∈ M0 i := by
      simp only [M0, Finset.mem_filter, Finset.mem_univ, true_and]
      left; exact le_refl _
    have hz_self : z ∈ M0 z := by
      simp only [M0, Finset.mem_filter, Finset.mem_univ, true_and]
      left; exact le_refl _
    let qi := i.val / b
    let qz := z.val / b
    have hqi_lt : qi < g := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt hg_cov)
    have hqz_lt : qz < g := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le z.isLt hg_cov)
    by_cases hsame : qi = qz
    · by_cases hlt : i.val < z.val
      · left
        refine ⟨hi_self, ?_⟩
        simp only [M, M0, Finset.mem_filter, Finset.mem_univ, true_and]
        left; exact ⟨hsame, Nat.le_of_lt hlt⟩
      · right
        have hgt : z.val < i.val := by
          have : i.val ≠ z.val := fun heq => hne (Fin.ext heq)
          omega
        refine ⟨?_, hz_self⟩
        simp only [M, M0, Finset.mem_filter, Finset.mem_univ, true_and]
        left; exact ⟨hsame.symm, Nat.le_of_lt hgt⟩
    · rcases cyclic_gap g qi qz k hqi_lt hqz_lt hsame hg_le_2k1 with
        ⟨d, hd1, hdk, heq⟩ | ⟨d, hd1, hdk, heq⟩
      · right
        refine ⟨?_, hz_self⟩
        simp only [M, M0, Finset.mem_filter, Finset.mem_univ, true_and]
        right
        exact ⟨d, hd1, hdk, heq⟩
      · left
        refine ⟨hi_self, ?_⟩
        simp only [M, M0, Finset.mem_filter, Finset.mem_univ, true_and]
        right
        exact ⟨d, hd1, hdk, heq⟩
  rcases build_blocks (by omega : 1 ≤ n) hr_le_h hg_pos hg_cov hg_min g (le_refl g) with
    ⟨B1, T, P, hSz1, hSpT, hSpP⟩
  by_cases hk0 : k = 0
  · let C : Circuit := { gates := B1.gates, output := 0 }
    refine ⟨M, C, rfl, hfits, ?_, ?_, ?_⟩
    · refine ⟨B1.hRB, B1.hOr2, fun _ i => ?_⟩
      have hi : i.val < g * 2 ^ r := lt_of_lt_of_le i.isLt hg_cov
      have hsp := hSpP i hi
      refine ⟨P i hi, hsp.1, fun l => ?_⟩
      rw [B1.hEval (P i hi) hsp.1 l, hsp.2.2]
      have hM0eq : M0 i = Finset.univ.filter (fun j : Fin n => j.val / b = i.val / b ∧ j.val ≤ i.val) := by
        ext j; simp only [M0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (h | ⟨d, h1, h2, _⟩)
          · exact h
          · rw [hk0, Nat.pow_zero] at h2; omega
        · intro h; left; exact h
      rw [show M false i = M0 i from rfl]
      change decide (l ∈ targetSupp n i (Finset.univ.filter (fun j : Fin n => j.val / b = i.val / b ∧ j.val ≤ i.val))) =
        decide (∃ j ∈ M0 i, l.val = 2 * j.val + (if j = i then 1 else 0))
      rw [← hM0eq]
      simp only [targetSupp, Finset.mem_image]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
      · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩
    · exact ⟨B1.lvl, B1.hLvl0, fun j hj => ⟨B1.hLvlLe j hj, B1.hLvlG j hj⟩⟩
    · change B1.gates.length ≤ n * k + 16 * n
      have h5 : g * (5 * b) = 5 * (g * b) := by ring
      dsimp [b] at h5 hgb_lt
      omega
  · have hk_pos : 1 ≤ k := by omega
    rcases build_dyadic (m := 2 * n) (H := h) (r := r) (k := k) (g := g) hg_pos (by omega)
      B1 T (fun q => ⟨(hSpT q).1, (hSpT q).2.1⟩) (k - 1) (by omega) with
      ⟨B2, D, hE2, hSz2, hSpD⟩
    have hpart_all : ∀ i : Fin n,
        ∃ c : Fin k → Nat,
          (∀ s : Fin k, i.val / b + 1 ≤ c s * 2 ^ s.val ∧
            (c s + 1) * 2 ^ s.val ≤ i.val / b + 2 ^ k ∧
            c s < 3 * 2 ^ (k - s.val)) ∧
          ∀ u : Nat, (i.val / b + 1 ≤ u ∧ u < i.val / b + 2 ^ k) ↔
            ∃ s : Fin k, c s * 2 ^ s.val ≤ u ∧ u < (c s + 1) * 2 ^ s.val := by
      intro i
      rcases dyadic_partition k (i.val / b + 1) with ⟨c, hcb, hccov⟩
      have hqi_lt : i.val / b < g := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt hg_cov)
      have hsub : i.val / b + 1 + 2 ^ k - 1 = i.val / b + 2 ^ k := by
        have h1 : i.val / b + 1 + 2 ^ k = (i.val / b + 2 ^ k) + 1 := by ring
        rw [h1, Nat.add_sub_cancel]
      rw [hsub] at hcb hccov
      refine ⟨c, fun s => ?_, hccov⟩
      have hbs := hcb s
      have hlt3 : (c s + 1) * 2 ^ s.val ≤ 3 * 2 ^ k - 1 := by
        have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hbs2 := hbs.2
        omega
      have hcs_lt : c s < 3 * 2 ^ (k - s.val) := by
        have hprod : 3 * 2 ^ (k - s.val) * 2 ^ s.val = 3 * 2 ^ k := by
          rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; have := s.isLt; omega
        have hpos : 0 < 2 ^ s.val := Nat.two_pow_pos s.val
        have hltm : c s * 2 ^ s.val < 3 * 2 ^ (k - s.val) * 2 ^ s.val := by
          have : c s * 2 ^ s.val + 2 ^ s.val = (c s + 1) * 2 ^ s.val := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right hltm
      exact ⟨hbs.1, hbs.2, hcs_lt⟩
    choose cPart hcBounds hcCov using hpart_all
    let P0 : Fin n → Nat := fun i => P i (lt_of_lt_of_le i.isLt hg_cov)
    let W : Fin n → Fin k → Nat := fun i s =>
      D ⟨s.val, by have := s.isLt; omega⟩ ⟨cPart i s, (hcBounds i s).2.2⟩
    rcases build_append_levels (m := 2 * n) (H := h) (n := n) (r := r) (k := k) (by omega) B2
      P0
      (fun i => by
        have hi : i.val < g * 2 ^ r := lt_of_lt_of_le i.isLt hg_cov
        have hsp := hSpP i hi
        exact ⟨by have := hsp.1; have := hE2.1; dsimp [P0]; omega,
          by dsimp [P0]; rw [(hE2.2 _ hsp.1).1]; exact hsp.2.1⟩)
      W
      (fun i s => by
        have hsp := hSpD ⟨s.val, by have := s.isLt; omega⟩ ⟨cPart i s, (hcBounds i s).2.2⟩
        exact ⟨hsp.1, hsp.2.1⟩)
      k (le_refl k) with ⟨B3, out, hE3, hLen3, hSp3⟩
    let C : Circuit := { gates := B3.gates, output := 0 }
    refine ⟨M, C, rfl, hfits, ?_, ?_, ?_⟩
    · refine ⟨B3.hRB, B3.hOr2, fun _ i => ?_⟩
      have hsp := hSp3 i
      refine ⟨out i, hsp.1, fun l => ?_⟩
      rw [B3.hEval (out i) hsp.1 l, hsp.2.2]
      have hsupp_eq : B2.supp (P0 i) ∪
          (Finset.univ.filter (fun s : Fin k => s.val < k)).biUnion (fun s => B2.supp (W i s)) =
          targetSupp n i (M0 i) := by
        have hi : i.val < g * 2 ^ r := lt_of_lt_of_le i.isLt hg_cov
        have hspPi := hSpP i hi
        dsimp only [P0]
        rw [(hE2.2 _ hspPi.1).2, hspPi.2.2]
        have hfilt_univ : Finset.univ.filter (fun s : Fin k => s.val < k) = Finset.univ := by
          ext s; simp
        rw [hfilt_univ]
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        have hW_mem : (∃ s : Fin k, x ∈ B2.supp (W i s)) ↔
            ∃ j : Fin n, (∃ d : Nat, 1 ≤ d ∧ d < 2 ^ k ∧ j.val / b = (i.val / b + d) % g) ∧
              (⟨2 * j.val, by omega⟩ : Fin (2 * n)) = x := by
          constructor
          · rintro ⟨s, hx⟩
            have hds := (hSpD ⟨s.val, by have := s.isLt; omega⟩ ⟨cPart i s, (hcBounds i s).2.2⟩).2.2
            dsimp [W] at hx
            rw [hds, Finset.mem_biUnion] at hx
            rcases hx with ⟨u, hu, hxu⟩
            rw [Finset.mem_Ico] at hu
            have hu_win : i.val / b + 1 ≤ u ∧ u < i.val / b + 2 ^ k :=
              (hcCov i u).mpr ⟨s, hu.1, hu.2⟩
            rw [(hSpT ⟨u % g, Nat.mod_lt u (by omega)⟩).2.2] at hxu
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxu
            rcases hxu with ⟨j, hjdiv, hjeq⟩
            refine ⟨j, ⟨u - i.val / b, by omega, by omega, ?_⟩, hjeq⟩
            have hu_eq : i.val / b + (u - i.val / b) = u := by omega
            rw [hu_eq]; exact hjdiv
          · rintro ⟨j, ⟨d, hd1, hdk, hjdiv⟩, hjeq⟩
            let u := i.val / b + d
            have hu_win : i.val / b + 1 ≤ u ∧ u < i.val / b + 2 ^ k := by dsimp [u]; omega
            rcases (hcCov i u).mp hu_win with ⟨s, hs1, hs2⟩
            refine ⟨s, ?_⟩
            dsimp [W]
            rw [(hSpD ⟨s.val, by have := s.isLt; omega⟩ ⟨cPart i s, (hcBounds i s).2.2⟩).2.2,
              Finset.mem_biUnion]
            refine ⟨u, Finset.mem_Ico.mpr ⟨hs1, hs2⟩, ?_⟩
            rw [(hSpT ⟨u % g, Nat.mod_lt u (by omega)⟩).2.2]
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j, hjdiv, hjeq⟩
        rw [hW_mem]
        simp only [targetSupp, M0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        have hno_self_mod : ∀ d : Nat, 1 ≤ d → d < 2 ^ k → i.val / b ≠ (i.val / b + d) % g := by
          intro d hd1 hdk hdiv
          have hqi_lt : i.val / b < g := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt hg_cov)
          have hd_lt : d < g := by omega
          by_cases hsum : i.val / b + d < g
          · rw [Nat.mod_eq_of_lt hsum] at hdiv; omega
          · have heq2 : (i.val / b + d) % g = i.val / b + d - g := by
              have h1 : i.val / b + d = (i.val / b + d - g) + g := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [heq2] at hdiv; omega
        constructor
        · rintro (⟨j, hj, hjeq⟩ | ⟨j, hjd, hjeq⟩)
          · exact ⟨j, Or.inl hj, hjeq⟩
          · have hjne : j ≠ i := by
              intro heq; subst heq
              rcases hjd with ⟨d, hd1, hdk, hdiv⟩
              exact hno_self_mod d hd1 hdk hdiv
            refine ⟨j, Or.inr hjd, ?_⟩
            rw [← hjeq]
            apply Fin.ext
            simp only [hjne, ↓reduceIte, Nat.add_zero]
        · rintro ⟨j, hj1 | hj2, hjeq⟩
          · left; exact ⟨j, hj1, hjeq⟩
          · right
            have hjne : j ≠ i := by
              intro heq; subst heq
              rcases hj2 with ⟨d, hd1, hdk, hdiv⟩
              exact hno_self_mod d hd1 hdk hdiv
            refine ⟨j, hj2, ?_⟩
            rw [← hjeq]
            apply Fin.ext
            simp only [hjne, ↓reduceIte, Nat.add_zero]
      rw [hsupp_eq]
      simp only [M, targetSupp, Finset.mem_image]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
      · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩
    · exact ⟨B3.lvl, B3.hLvl0, fun j hj => ⟨B3.hLvlLe j hj, B3.hLvlG j hj⟩⟩
    · change B3.gates.length ≤ n * k + 16 * n
      have h5 : g * (5 * b) = 5 * (g * b) := by ring
      dsimp [b] at h5 hgb_lt
      omega

theorem main :
    ∀ n : Nat, 3 ≤ n →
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
      ∀ h r : Nat, 2 ≤ h → 2^h ≤ n → n < 2^(h+1) →
      2^r ≤ 2^(h+1)-n → 2^(h+1)-n < 2^(r+1) →
      (∀ M C, fits M → makes M C → shallow C h → n*(h-r) ≤ C.size) ∧
      ∃ M C, M false = M true ∧ fits M ∧ makes M C ∧ shallow C h ∧
        C.size ≤ n*(h-r)+16*n := by
  intro n hn3 fits makes shallow h r hh hlo hhi hrlo hrhi
  constructor
  · intro M C hf hm hs
    exact lower_bound hn3 hh hlo hhi hrlo hrhi M C hf hm hs
  · exact upper_bound hn3 hh hlo hhi hrlo

end PEqualNP.Outside.L_lib_1841_aux

theorem PEqualNP.Outside.L_lib_1841 :
∀ n : Nat, 3 ≤ n →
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
  ∀ h r : Nat, 2 ≤ h → 2^h ≤ n → n < 2^(h+1) →
  2^r ≤ 2^(h+1)-n → 2^(h+1)-n < 2^(r+1) →
  (∀ M C, fits M → makes M C → shallow C h → n*(h-r) ≤ C.size) ∧
  ∃ M C, M false = M true ∧ fits M ∧ makes M C ∧ shallow C h ∧
    C.size ≤ n*(h-r)+16*n := by
  exact PEqualNP.Outside.L_lib_1841_aux.main
