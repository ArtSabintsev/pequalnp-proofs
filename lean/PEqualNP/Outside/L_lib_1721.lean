import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1721_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

noncomputable section
open Classical

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

lemma foldl_step_len_prefix (gs : List Gate) :
    ∀ w : List Bool,
      (gs.foldl stepWires w).length = w.length + gs.length ∧
      ∀ i < w.length, (gs.foldl stepWires w).getD i false = w.getD i false := by
  induction gs with
  | nil =>
    intro w
    exact ⟨by simp, fun _ _ => rfl⟩
  | cons g gs ih =>
    intro w
    dsimp only [List.foldl]
    have hlen1 : (stepWires w g).length = w.length + 1 := by simp [stepWires]
    have hpref1 : ∀ i < w.length, (stepWires w g).getD i false = w.getD i false := by
      intro i hi
      simp only [stepWires, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi]
    rcases ih (stepWires w g) with ⟨hl, hp⟩
    refine ⟨by simp only [List.length_cons, hl, hlen1]; omega, fun i hi => ?_⟩
    rw [hp i (by omega), hpref1 i hi]

lemma wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length :=
  (foldl_step_len_prefix C.gates inp).1

lemma wires_getD_input (C : Circuit) (inp : List Bool) (i : Nat) (hi : i < inp.length) :
    (C.wires inp).getD i false = inp.getD i false :=
  (foldl_step_len_prefix C.gates inp).2 i hi

lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : Nat) (hj : j < C.gates.length)
    (hread : ∀ i ∈ (gateAt C j).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map (fun i => (C.wires inp).getD i false)) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j]'hj :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2, h1]
  have hgj : gateAt C j = C.gates[j]'hj := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hcw : C.wires inp = C.gates.foldl stepWires inp := rfl
  rw [hcw, hsplit, List.foldl_append]
  set w0 := (C.gates.take j).foldl stepWires inp
  have hw0_len : w0.length = inp.length + j := by
    have h1 : w0.length = inp.length + (C.gates.take j).length :=
      (foldl_step_len_prefix (C.gates.take j) inp).1
    have h2 : (C.gates.take j).length = j := List.length_take_of_le (le_of_lt hj)
    omega
  have hstep : (C.gates[j]'hj :: C.gates.drop (j + 1)).foldl stepWires w0 =
      (C.gates.drop (j + 1)).foldl stepWires (stepWires w0 (C.gates[j]'hj)) := rfl
  rw [hstep]
  have hlen1 : (stepWires w0 (C.gates[j]'hj)).length = w0.length + 1 := by simp [stepWires]
  have hget_last : (stepWires w0 (C.gates[j]'hj)).getD w0.length false =
      (C.gates[j]'hj).op.eval ((C.gates[j]'hj).inputs.map (fun i => w0.getD i false)) := by
    simp only [stepWires, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (le_refl _)]
    simp
  rw [← hw0_len, (foldl_step_len_prefix (C.gates.drop (j + 1)) (stepWires w0 (C.gates[j]'hj))).2
    w0.length (by omega), hget_last, hgj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < w0.length := by rw [hw0_len]; exact hread i (hgj ▸ hi)
  have hpref1 : (stepWires w0 (C.gates[j]'hj)).getD i false = w0.getD i false := by
    simp only [stepWires, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hi_lt]
  have hpref2 := (foldl_step_len_prefix (C.gates.drop (j + 1)) (stepWires w0 (C.gates[j]'hj))).2 i
    (by omega)
  rw [hpref2, hpref1]

lemma foldl_or_all_false (gs : List Gate) (hor : ∀ g ∈ gs, g.op = GateOp.or) :
    ∀ w : List Bool, (∀ i, w.getD i false = false) →
      ∀ i, (gs.foldl stepWires w).getD i false = false := by
  induction gs with
  | nil => intro w hw i; exact hw i
  | cons g gs ih =>
    intro w hw i
    have hg : g.op = GateOp.or := hor g (by simp)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.or := fun g' hg' => hor g' (List.mem_cons_of_mem _ hg')
    have hev : g.op.eval (g.inputs.map (fun j => w.getD j false)) = false := by
      rw [hg]
      simp only [GateOp.eval]
      cases h : (g.inputs.map (fun j => w.getD j false)).any id
      · rfl
      · exfalso
        simp only [List.any_eq_true, List.mem_map, id_eq] at h
        rcases h with ⟨b, ⟨j, _, hjb⟩, rfl⟩
        rw [hw j] at hjb
        exact Bool.false_ne_true hjb
    apply ih hgs (stepWires w g)
    intro j
    by_cases hlt : j < w.length
    · simp only [stepWires, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using hw j
    · by_cases heq : j = w.length
      · subst heq
        rw [List.getD_eq_getElem?_getD]
        dsimp only [stepWires]
        rw [List.getElem?_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact hev
      · simp only [stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl

def shiftMap (m off gStart u : Nat) : Nat :=
  if u < m then off + u else gStart + (u - m)

def shiftGates (m off gStart : Nat) : Nat → List Gate → List Gate
  | _, [] => []
  | idx, g :: gs =>
    let g' : Gate := ⟨GateOp.or, (g.inputs.filter (fun u => decide (u < m + idx))).map (shiftMap m off gStart)⟩
    g' :: shiftGates m off gStart (idx + 1) gs

lemma shiftGates_len (m off gStart : Nat) :
    ∀ (idx : Nat) (gs : List Gate), (shiftGates m off gStart idx gs).length = gs.length
  | _, [] => rfl
  | idx, _ :: gs => by simp [shiftGates, shiftGates_len m off gStart (idx + 1) gs]

lemma shiftGates_or (m off gStart : Nat) :
    ∀ (idx : Nat) (gs : List Gate),
      (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
      ∀ g ∈ shiftGates m off gStart idx gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2
  | _, [], _, _, hg => by simp [shiftGates] at hg
  | idx, g :: gs, hgs, g', hg' => by
    simp only [shiftGates, List.mem_cons] at hg'
    rcases hg' with rfl | hrest
    · refine ⟨rfl, ?_⟩
      simp only [List.length_map]
      exact le_trans (List.length_filter_le _ _) (hgs g (by simp)).2
    · exact shiftGates_or m off gStart (idx + 1) gs
        (fun h hh => hgs h (List.mem_cons_of_mem _ hh)) g' hrest

lemma foldl_shiftGates_eval (m off gStart : Nat) (hoff : off + m ≤ gStart) :
    ∀ (idx : Nat) (gs : List Gate),
      (∀ g ∈ gs, g.op = GateOp.or) →
      ∀ (w W : List Bool),
        w.length = m + idx → W.length = gStart + idx →
        (∀ u < m + idx, W.getD (shiftMap m off gStart u) false = w.getD u false) →
        ∀ u < m + idx + gs.length,
          ((shiftGates m off gStart idx gs).foldl stepWires W).getD (shiftMap m off gStart u) false =
            (gs.foldl stepWires w).getD u false := by
  intro idx gs
  induction gs generalizing idx with
  | nil =>
    intro _ w W _ _ hmatch u hu
    simp only [List.length_nil, Nat.add_zero] at hu
    exact hmatch u hu
  | cons g gs ih =>
    intro hgs w W hwl hWl hmatch u hu
    dsimp only [shiftGates, List.foldl]
    have hg_or : g.op = GateOp.or := hgs g (by simp)
    have hgs_or : ∀ g' ∈ gs, g'.op = GateOp.or := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    let g' : Gate :=
      ⟨GateOp.or, (g.inputs.filter (fun v => decide (v < m + idx))).map (shiftMap m off gStart)⟩
    have hev_eq :
        g'.op.eval (g'.inputs.map (fun j => W.getD j false)) =
          g.op.eval (g.inputs.map (fun j => w.getD j false)) := by
      rw [hg_or]
      simp only [g', GateOp.eval]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_map, List.mem_filter, id_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨_, ⟨v, ⟨hv_in, hv_lt⟩, rfl⟩, rfl⟩, htrue⟩
        rw [hmatch v hv_lt] at htrue
        exact ⟨true, ⟨v, hv_in, htrue⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv_in, htrue⟩, rfl⟩
        have hv_lt : v < m + idx := by
          by_contra hge
          have hnone : w[v]? = none := List.getElem?_eq_none (by omega)
          simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at htrue
          exact Bool.false_ne_true htrue
        refine ⟨true, ⟨shiftMap m off gStart v, ⟨v, ⟨hv_in, hv_lt⟩, rfl⟩, ?_⟩, rfl⟩
        rw [hmatch v hv_lt]
        exact htrue
    have hmatch' : ∀ v < m + (idx + 1),
        (stepWires W g').getD (shiftMap m off gStart v) false = (stepWires w g).getD v false := by
      intro v hv
      by_cases hvlt : v < m + idx
      · have hmap_lt : shiftMap m off gStart v < W.length := by
          dsimp only [shiftMap]
          split_ifs <;> omega
        simp only [stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left hmap_lt, List.getElem?_append_left (by omega : v < w.length)]
        simpa [List.getD_eq_getElem?_getD] using hmatch v hvlt
      · have hveq : v = m + idx := by omega
        subst hveq
        have hmap_eq : shiftMap m off gStart (m + idx) = W.length := by
          dsimp only [shiftMap]
          have hnot : ¬ (m + idx < m) := by omega
          simp only [hnot, ↓reduceIte]
          omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hmap_eq]
        dsimp only [stepWires]
        rw [List.getElem?_append_right (le_refl _), ← hwl, List.getElem?_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact hev_eq
    have hu' : u < m + (idx + 1) + gs.length := by simp only [List.length_cons] at hu; omega
    exact ih (idx + 1) hgs_or (stepWires w g) (stepWires W g')
      (by simp [stepWires, hwl]; omega) (by simp [stepWires, hWl]; omega) hmatch' u hu'

def decPred (r budget : Nat) : Prop :=
  ∃ C : Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : Nat, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))

lemma dec_one_zero : decPred 1 0 := by
  refine ⟨⟨[], 0⟩, by simp [Circuit.size], by simp, fun x => ?_⟩
  refine ⟨if x.val = 0 then 0 else 1, fun i => ?_⟩
  fin_cases x <;> fin_cases i <;> decide

lemma dec_combine {a b sa sb : Nat} (ha : 0 < a) (hb : 0 < b)
    (h1 : decPred a sa) (h2 : decPred b sb) :
    decPred (a + b) (sa + sb + 2 ^ (a + b)) := by
  rcases h1 with ⟨C1, hC1_sz, hC1_or, hC1_ev⟩
  rcases h2 with ⟨C2, hC2_sz, hC2_or, hC2_ev⟩
  let w1 : Fin (2 ^ a) → Nat := fun x => Classical.choose (hC1_ev x)
  have hw1_ev : ∀ x i,
      (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i)))).getD (w1 x) false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) :=
    fun x => Classical.choose_spec (hC1_ev x)
  have hw1_lt : ∀ x : Fin (2 ^ a), w1 x < 2 * a + C1.gates.length := by
    intro x
    by_contra hge
    let i0 : Fin (2 * a) := ⟨if x.val.testBit 0 then 1 else 0, by split_ifs <;> omega⟩
    have h1 := hw1_ev x i0
    have hlen : (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i0)))).length =
        2 * a + C1.gates.length := by
      rw [wires_len]; simp
    have hnone : (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i0))))[w1 x]? = none :=
      List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h1
    dsimp only [i0] at h1
    cases hx0 : x.val.testBit 0 <;> simp [hx0] at h1
  let w2 : Fin (2 ^ b) → Nat := fun x => Classical.choose (hC2_ev x)
  have hw2_ev : ∀ x i,
      (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i)))).getD (w2 x) false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) :=
    fun x => Classical.choose_spec (hC2_ev x)
  have hw2_lt : ∀ x : Fin (2 ^ b), w2 x < 2 * b + C2.gates.length := by
    intro x
    by_contra hge
    let i0 : Fin (2 * b) := ⟨if x.val.testBit 0 then 1 else 0, by split_ifs <;> omega⟩
    have h1 := hw2_ev x i0
    have hlen : (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i0)))).length =
        2 * b + C2.gates.length := by
      rw [wires_len]; simp
    have hnone : (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i0))))[w2 x]? = none :=
      List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h1
    dsimp only [i0] at h1
    cases hx0 : x.val.testBit 0 <;> simp [hx0] at h1
  let r := a + b
  let s1 := C1.gates.length
  let s2 := C2.gates.length
  let gs1 := shiftGates (2 * a) 0 (2 * r) 0 C1.gates
  let gs2 := shiftGates (2 * b) (2 * a) (2 * r + s1) 0 C2.gates
  let topGate : Fin (2 ^ r) → Gate := fun x =>
    let x1 : Fin (2 ^ a) := ⟨x.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩
    let x2 : Fin (2 ^ b) := ⟨x.val / 2 ^ a, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr (by
      rw [mul_comm, ← pow_add]; exact x.isLt)⟩
    ⟨GateOp.or, [shiftMap (2 * a) 0 (2 * r) (w1 x1),
                 shiftMap (2 * b) (2 * a) (2 * r + s1) (w2 x2)]⟩
  let gsTop := (List.finRange (2 ^ r)).map topGate
  let C : Circuit := ⟨gs1 ++ gs2 ++ gsTop, 0⟩
  have hgs1_len : gs1.length = s1 := shiftGates_len (2 * a) 0 (2 * r) 0 C1.gates
  have hgs2_len : gs2.length = s2 := shiftGates_len (2 * b) (2 * a) (2 * r + s1) 0 C2.gates
  have htop_len : gsTop.length = 2 ^ r := by simp [gsTop]
  have hC_sz : C.size ≤ sa + sb + 2 ^ r := by
    simp only [C, Circuit.size, List.length_append, hgs1_len, hgs2_len, htop_len]
    have hs1 : s1 ≤ sa := hC1_sz
    have hs2 : s2 ≤ sb := hC2_sz
    omega
  have hC_or : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
    intro g hg
    simp only [C, List.mem_append] at hg
    rcases hg with (h1 | h2) | h3
    · exact shiftGates_or (2 * a) 0 (2 * r) 0 C1.gates hC1_or g h1
    · exact shiftGates_or (2 * b) (2 * a) (2 * r + s1) 0 C2.gates hC2_or g h2
    · simp only [gsTop, List.mem_map] at h3
      rcases h3 with ⟨x, _, rfl⟩
      exact ⟨rfl, by simp [topGate]⟩
  refine ⟨C, hC_sz, hC_or, fun x => ?_⟩
  refine ⟨2 * r + s1 + s2 + x.val, fun i => ?_⟩
  let inp : List Bool := List.ofFn (fun h : Fin (2 * r) => decide (h = i))
  have hinp_len : inp.length = 2 * r := by simp [inp]
  let x1 : Fin (2 ^ a) := ⟨x.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩
  let x2 : Fin (2 ^ b) := ⟨x.val / 2 ^ a, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr (by
    rw [mul_comm, ← pow_add]; exact x.isLt)⟩
  let u1 := shiftMap (2 * a) 0 (2 * r) (w1 x1)
  let u2 := shiftMap (2 * b) (2 * a) (2 * r + s1) (w2 x2)
  have hu1_lt : u1 < 2 * r + s1 := by
    dsimp only [u1, shiftMap]; have := hw1_lt x1; split_ifs <;> omega
  have hu2_lt : u2 < 2 * r + s1 + s2 := by
    dsimp only [u2, shiftMap]; have := hw2_lt x2; split_ifs <;> omega
  have hpow_r : 2 ^ r = 2 ^ (a + b) := rfl
  have hidx_top : s1 + s2 + x.val < C.gates.length := by
    simp only [C, List.length_append, hgs1_len, hgs2_len, htop_len]; have := x.isLt; omega
  have hgate_top : gateAt C (s1 + s2 + x.val) = ⟨GateOp.or, [u1, u2]⟩ := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_top,
      Option.getD_some, C]
    have h1 : (gs1 ++ gs2 ++ gsTop)[s1 + s2 + x.val]'hidx_top = gsTop[x.val]'(by have := x.isLt; omega) := by
      rw [List.getElem_append_right (by simp [hgs1_len, hgs2_len])]
      congr 1; simp only [List.length_append, hgs1_len, hgs2_len]; omega
    rw [h1]
    simp only [gsTop, List.getElem_map, List.getElem_finRange, topGate, u1, u2, x1, x2]
    rfl
  have hread_top : ∀ v ∈ (gateAt C (s1 + s2 + x.val)).inputs, v < inp.length + (s1 + s2 + x.val) := by
    rw [hgate_top]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega
  have htop_eval : (C.wires inp).getD (2 * r + s1 + s2 + x.val) false =
      ((C.wires inp).getD u1 false || (C.wires inp).getD u2 false) := by
    have hpos : 2 * r + s1 + s2 + x.val = inp.length + (s1 + s2 + x.val) := by omega
    rw [hpos, wires_getD_gate C inp (s1 + s2 + x.val) hidx_top hread_top, hgate_top]
    simp [GateOp.eval]
  rw [htop_eval]
  set W1 := gs1.foldl stepWires inp
  set W2 := gs2.foldl stepWires W1
  have hW1_len : W1.length = 2 * r + s1 := by
    have := (foldl_step_len_prefix gs1 inp).1; rw [hinp_len, hgs1_len] at this; exact this
  have hW2_len : W2.length = 2 * r + s1 + s2 := by
    have := (foldl_step_len_prefix gs2 W1).1; rw [hW1_len, hgs2_len] at this; exact this
  have hC_eq : C.wires inp = gsTop.foldl stepWires W2 := by
    change (gs1 ++ gs2 ++ gsTop).foldl stepWires inp = _
    rw [List.foldl_append, List.foldl_append]
  have hu1_W1 : (C.wires inp).getD u1 false = W1.getD u1 false := by
    rw [hC_eq, (foldl_step_len_prefix gsTop W2).2 u1 (by omega),
      (foldl_step_len_prefix gs2 W1).2 u1 (by omega)]
  have hu2_W2 : (C.wires inp).getD u2 false = W2.getD u2 false := by
    rw [hC_eq, (foldl_step_len_prefix gsTop W2).2 u2 (by omega)]
  rw [hu1_W1, hu2_W2]
  by_cases hi_low : i.val < 2 * a
  · let i1 : Fin (2 * a) := ⟨i.val, hi_low⟩
    have hW1_u1 : W1.getD u1 false =
        (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i1)))).getD (w1 x1) false := by
      apply foldl_shiftGates_eval (2 * a) 0 (2 * r) (by omega) 0 C1.gates
        (fun g hg => (hC1_or g hg).1) (List.ofFn (fun h : Fin (2 * a) => decide (h = i1))) inp
        (by simp) (by omega) ?_ (w1 x1) (by simpa using hw1_lt x1)
      intro u hu
      have hu' : u < 2 * a := by omega
      have hmap : shiftMap (2 * a) 0 (2 * r) u = u := by simp [shiftMap, hu']
      rw [hmap]
      simp only [inp, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
        List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * a) => decide (h = i1))).length),
        List.getElem_ofFn, Option.getD_some]
      apply decide_eq_decide.mpr
      simp [Fin.ext_iff, i1]
    have hW2_u2 : W2.getD u2 false = false := by
      have h1 : W2.getD u2 false = (C2.wires (List.replicate (2 * b) false)).getD (w2 x2) false := by
        apply foldl_shiftGates_eval (2 * b) (2 * a) (2 * r + s1) (by omega) 0 C2.gates
          (fun g hg => (hC2_or g hg).1) (List.replicate (2 * b) false) W1
          (by simp) (by omega) ?_ (w2 x2) (by simpa using hw2_lt x2)
        intro u hu
        have hu' : u < 2 * b := by omega
        have hmap : shiftMap (2 * b) (2 * a) (2 * r + s1) u = 2 * a + u := by simp [shiftMap, hu']
        rw [hmap, (foldl_step_len_prefix gs1 inp).2 (2 * a + u) (by omega)]
        simp only [inp, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : 2 * a + u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
          List.getElem?_eq_getElem (by simp; omega : u < (List.replicate (2 * b) false).length),
          List.getElem_ofFn, List.getElem_replicate, Option.getD_some]
        have hne : (⟨2 * a + u, by omega⟩ : Fin (2 * r)) ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      rw [h1]
      apply foldl_or_all_false C2.gates (fun g hg => (hC2_or g hg).1) (List.replicate (2 * b) false)
      intro j
      by_cases hj : j < 2 * b
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : j < (List.replicate (2 * b) false).length)]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (List.replicate (2 * b) false).length ≤ j)]
    rw [hW1_u1, hW2_u2, Bool.or_false, hw1_ev x1 i1]
    have hbit : x1.val.testBit (i1.val / 2) = x.val.testBit (i.val / 2) := by
      dsimp only [x1, i1]
      rw [Nat.testBit_mod_two_pow]
      have : i.val / 2 < a := by omega
      simp [this]
    rw [hbit]
  · let i2 : Fin (2 * b) := ⟨i.val - 2 * a, by have := i.isLt; omega⟩
    have hW1_u1 : W1.getD u1 false = false := by
      have h1 : W1.getD u1 false = (C1.wires (List.replicate (2 * a) false)).getD (w1 x1) false := by
        apply foldl_shiftGates_eval (2 * a) 0 (2 * r) (by omega) 0 C1.gates
          (fun g hg => (hC1_or g hg).1) (List.replicate (2 * a) false) inp
          (by simp) (by omega) ?_ (w1 x1) (by simpa using hw1_lt x1)
        intro u hu
        have hu' : u < 2 * a := by omega
        have hmap : shiftMap (2 * a) 0 (2 * r) u = u := by simp [shiftMap, hu']
        rw [hmap]
        simp only [inp, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
          List.getElem?_eq_getElem (by simp; omega : u < (List.replicate (2 * a) false).length),
          List.getElem_ofFn, List.getElem_replicate, Option.getD_some]
        have hne : (⟨u, by omega⟩ : Fin (2 * r)) ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      rw [h1]
      apply foldl_or_all_false C1.gates (fun g hg => (hC1_or g hg).1) (List.replicate (2 * a) false)
      intro j
      by_cases hj : j < 2 * a
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : j < (List.replicate (2 * a) false).length)]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (List.replicate (2 * a) false).length ≤ j)]
    have hW2_u2 : W2.getD u2 false =
        (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i2)))).getD (w2 x2) false := by
      apply foldl_shiftGates_eval (2 * b) (2 * a) (2 * r + s1) (by omega) 0 C2.gates
        (fun g hg => (hC2_or g hg).1) (List.ofFn (fun h : Fin (2 * b) => decide (h = i2))) W1
        (by simp) (by omega) ?_ (w2 x2) (by simpa using hw2_lt x2)
      intro u hu
      have hu' : u < 2 * b := by omega
      have hmap : shiftMap (2 * b) (2 * a) (2 * r + s1) u = 2 * a + u := by simp [shiftMap, hu']
      rw [hmap, (foldl_step_len_prefix gs1 inp).2 (2 * a + u) (by omega)]
      simp only [inp, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega : 2 * a + u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
        List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * b) => decide (h = i2))).length),
        List.getElem_ofFn, Option.getD_some]
      apply decide_eq_decide.mpr
      simp only [Fin.ext_iff, i2]
      omega
    rw [hW1_u1, hW2_u2, Bool.false_or, hw2_ev x2 i2]
    have hbit : x2.val.testBit (i2.val / 2) = x.val.testBit (i.val / 2) := by
      dsimp only [x2, i2]
      rw [Nat.testBit_div_two_pow]
      congr 1; omega
    have hmod : i2.val % 2 = i.val % 2 := by dsimp only [i2]; omega
    rw [hbit, hmod]

def wireSet (m : Nat) (D : Circuit) (u : Nat) : Finset (Fin m) :=
  if h : u < m then {⟨u, h⟩}
  else
    let g := gateAt D (u - m)
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    if _ha : a < u then
      if _hb : b < u then wireSet m D a ∪ wireSet m D b
      else ∅
    else ∅
termination_by u

lemma wireSet_input (m : Nat) (D : Circuit) {u : Nat} (hu : u < m) :
    wireSet m D u = {⟨u, hu⟩} := by
  rw [wireSet]; simp [hu]

lemma wireSet_gate (m : Nat) (D : Circuit)
    (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {u : Nat} (hge : m ≤ u) (hlt : u < m + D.gates.length) :
    let g := gateAt D (u - m)
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    a < u ∧ b < u ∧ g.op = GateOp.or ∧ g.inputs = [a, b] ∧
    wireSet m D u = wireSet m D a ∪ wireSet m D b := by
  have hj : u - m < D.gates.length := by omega
  have hgj : gateAt D (u - m) = D.gates[u - m]'hj := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hg_mem : gateAt D (u - m) ∈ D.gates := by rw [hgj]; exact List.getElem_mem hj
  rcases hor _ hg_mem with ⟨hg_op, hg_len⟩
  rcases List.length_eq_two.mp hg_len with ⟨a0, b0, hlist⟩
  have ha_eq : (gateAt D (u - m)).inputs.getD 0 0 = a0 := by simp [hlist]
  have hb_eq : (gateAt D (u - m)).inputs.getD 1 0 = b0 := by simp [hlist]
  have ha_lt : a0 < u := by
    have h1 := hrb (u - m) hj a0 (by rw [hlist]; simp); omega
  have hb_lt : b0 < u := by
    have h1 := hrb (u - m) hj b0 (by rw [hlist]; simp); omega
  dsimp only
  rw [ha_eq, hb_eq]
  refine ⟨ha_lt, hb_lt, hg_op, hlist, ?_⟩
  rw [wireSet]
  have hnot : ¬ (u < m) := by omega
  simp only [hnot, ↓reduceDIte, ha_eq, hb_eq, ha_lt, hb_lt]

lemma eval_wireSet_any (m : Nat) (D : Circuit)
    (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ u < m + D.gates.length, ∀ inp : List Bool, inp.length = m →
      (D.wires inp).getD u false =
        decide (∃ i ∈ wireSet m D u, inp.getD i.val false = true) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu inp hinp
    by_cases hlt : u < m
    · rw [wires_getD_input D inp u (by omega), wireSet_input m D hlt]
      simp only [Finset.mem_singleton, exists_eq_left]
      cases inp.getD u false <;> rfl
    · have hge : m ≤ u := by omega
      rcases wireSet_gate m D hrb hor hge hu with ⟨ha_lt, hb_lt, hg_op, hg_in, hws⟩
      set a := (gateAt D (u - m)).inputs.getD 0 0
      set b := (gateAt D (u - m)).inputs.getD 1 0
      have hj : u - m < D.gates.length := by omega
      have hread : ∀ v ∈ (gateAt D (u - m)).inputs, v < inp.length + (u - m) := by
        intro v hv; have := hrb (u - m) hj v hv; omega
      have hu_eq : u = inp.length + (u - m) := by omega
      rw [hu_eq, wires_getD_gate D inp (u - m) hj hread, hg_op, hg_in]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      rw [ih a ha_lt (by omega) inp hinp, ih b hb_lt (by omega) inp hinp, ← hu_eq, hws,
        Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
      constructor
      · rintro (⟨i, hi, hv⟩ | ⟨i, hi, hv⟩)
        · exact ⟨i, Or.inl hi, hv⟩
        · exact ⟨i, Or.inr hi, hv⟩
      · rintro ⟨i, hi | hi, hv⟩
        · exact Or.inl ⟨i, hi, hv⟩
        · exact Or.inr ⟨i, hi, hv⟩

lemma eval_wireSet (m : Nat) (D : Circuit)
    (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (u : Nat) (hu : u < m + D.gates.length) (l : Fin m) :
    (D.wires (List.ofFn (fun h : Fin m => decide (h = l)))).getD u false =
      decide (l ∈ wireSet m D u) := by
  rw [eval_wireSet_any m D hrb hor u hu _ (by simp)]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, hi, hv⟩
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : i.val < (List.ofFn (fun h : Fin m => decide (h = l))).length),
      List.getElem_ofFn, Option.getD_some, Fin.eta, decide_eq_true_eq] at hv
    exact hv ▸ hi
  · intro hl
    refine ⟨l, hl, ?_⟩
    simp [List.getD_eq_getElem?_getD]

lemma normalize_or_circuit (m : Nat) (gs : List Gate)
    (hor : ∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2) :
    ∃ (gs' : List Gate) (live : Nat → Option Nat),
      gs'.length ≤ gs.length ∧
      ReadsBack m ⟨gs', 0⟩ ∧
      (∀ g ∈ gs', g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ u < m + gs.length, ∀ w', live u = some w' → w' < m + gs'.length) ∧
      ∀ (inp : List Bool), inp.length = m → ∀ u < m + gs.length,
        match live u with
        | none => (gs.foldl stepWires inp).getD u false = false
        | some w' => (gs.foldl stepWires inp).getD u false = (gs'.foldl stepWires inp).getD w' false := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[], fun u => if u < m then some u else none, by simp, fun j hj => by simp at hj,
      by simp, ?_, ?_⟩
    · intro u hu w' hl
      simp only [List.length_nil, Nat.add_zero] at hu
      simp only [hu, ↓reduceIte, Option.some.injEq] at hl
      omega
    · intro inp hinp u hu
      simp only [List.length_nil, Nat.add_zero] at hu
      simp [hu]
  | append_singleton gs g ih =>
    have hgs_or : ∀ g' ∈ gs, g'.op = GateOp.or ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hor g' (List.mem_append_left _ hg')
    have hg_or : g.op = GateOp.or ∧ g.inputs.length ≤ 2 := hor g (by simp)
    rcases ih hgs_or with ⟨gs', live, hlen, hrb, hor', hlt, hev⟩
    let ins := (g.inputs.filter (fun v => decide (v < m + gs.length))).filterMap live
    have hins_le : ins.length ≤ 2 :=
      le_trans (List.length_filterMap_le _ _) (le_trans (List.length_filter_le _ _) hg_or.2)
    have hins_lt : ∀ w' ∈ ins, w' < m + gs'.length := by
      intro w' hw'
      simp only [ins, List.mem_filterMap, List.mem_filter, decide_eq_true_eq] at hw'
      rcases hw' with ⟨v, ⟨_, hvlt⟩, hlv⟩
      exact hlt v hvlt w' hlv
    have hins_eval : ∀ (inp : List Bool), inp.length = m →
        g.op.eval (g.inputs.map (fun v => (gs.foldl stepWires inp).getD v false)) =
          ins.any (fun w' => (gs'.foldl stepWires inp).getD w' false) := by
      intro inp hinp
      rw [hg_or.1]
      simp only [GateOp.eval]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_map, id_eq, ins, List.mem_filterMap, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨v, hv_in, hv_true⟩, rfl⟩
        have hv_lt : v < m + gs.length := by
          by_contra hge
          have hwl := (foldl_step_len_prefix gs inp).1
          have hnone : (gs.foldl stepWires inp)[v]? = none := List.getElem?_eq_none (by omega)
          simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at hv_true
          exact Bool.false_ne_true hv_true
        have he := hev inp hinp v hv_lt
        cases hlv : live v with
        | none =>
          rw [hlv] at he
          rw [he] at hv_true
          exact absurd hv_true (by decide)
        | some w' =>
          rw [hlv] at he
          refine ⟨w', ⟨v, ⟨hv_in, hv_lt⟩, hlv⟩, ?_⟩
          rw [← he]; exact hv_true
      · rintro ⟨w', ⟨v, ⟨hv_in, hv_lt⟩, hlv⟩, hw'_true⟩
        have he := hev inp hinp v hv_lt
        rw [hlv] at he
        exact ⟨true, ⟨v, hv_in, he.trans hw'_true⟩, rfl⟩
    have hstep_len : ∀ inp : List Bool, inp.length = m → (gs.foldl stepWires inp).length = m + gs.length := by
      intro inp hinp; rw [(foldl_step_len_prefix gs inp).1, hinp]
    cases hins : ins with
    | nil =>
      refine ⟨gs', fun u => if u = m + gs.length then none else live u,
        by simp only [List.length_append, List.length_singleton]; omega, hrb, hor', ?_, ?_⟩
      · intro u hu w' hl
        by_cases heq : u = m + gs.length
        · simp [heq] at hl
        · simp only [heq, ↓reduceIte] at hl
          have hu' : u < m + gs.length := by simp only [List.length_append, List.length_singleton] at hu; omega
          exact hlt u hu' w' hl
      · intro inp hinp u hu
        rw [List.foldl_append]
        dsimp only [List.foldl]
        by_cases heq : u = m + gs.length
        · subst heq
          simp only [↓reduceIte]
          rw [List.getD_eq_getElem?_getD]
          dsimp only [stepWires]
          rw [← hstep_len inp hinp, List.getElem?_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hins_eval inp hinp, hins]
          rfl
        · simp only [heq, ↓reduceIte]
          have hu' : u < m + gs.length := by simp only [List.length_append, List.length_singleton] at hu; omega
          have hpref : (stepWires (gs.foldl stepWires inp) g).getD u false =
              (gs.foldl stepWires inp).getD u false := by
            simp only [stepWires, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [hstep_len inp hinp]; exact hu')]
          have he := hev inp hinp u hu'
          cases hlv : live u <;> simp only [hlv] at he ⊢ <;> rw [hpref, he]
    | cons a rest =>
      cases rest with
      | nil =>
        have ha_lt : a < m + gs'.length := hins_lt a (by rw [hins]; simp)
        refine ⟨gs', fun u => if u = m + gs.length then some a else live u,
          by simp only [List.length_append, List.length_singleton]; omega, hrb, hor', ?_, ?_⟩
        · intro u hu w' hl
          by_cases heq : u = m + gs.length
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hl
            exact hl ▸ ha_lt
          · simp only [heq, ↓reduceIte] at hl
            have hu' : u < m + gs.length := by simp only [List.length_append, List.length_singleton] at hu; omega
            exact hlt u hu' w' hl
        · intro inp hinp u hu
          rw [List.foldl_append]
          dsimp only [List.foldl]
          by_cases heq : u = m + gs.length
          · subst heq
            simp only [↓reduceIte]
            rw [List.getD_eq_getElem?_getD]
            dsimp only [stepWires]
            rw [← hstep_len inp hinp, List.getElem?_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hins_eval inp hinp, hins]
            simp
          · simp only [heq, ↓reduceIte]
            have hu' : u < m + gs.length := by simp only [List.length_append, List.length_singleton] at hu; omega
            have hpref : (stepWires (gs.foldl stepWires inp) g).getD u false =
                (gs.foldl stepWires inp).getD u false := by
              simp only [stepWires, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by rw [hstep_len inp hinp]; exact hu')]
            have he := hev inp hinp u hu'
            cases hlv : live u <;> simp only [hlv] at he ⊢ <;> rw [hpref, he]
      | cons b rest' =>
        have hrest'_nil : rest' = [] := by
          rw [hins] at hins_le
          cases rest' with
          | nil => rfl
          | cons _ _ => simp at hins_le
        subst hrest'_nil
        have ha_lt : a < m + gs'.length := hins_lt a (by rw [hins]; simp)
        have hb_lt : b < m + gs'.length := hins_lt b (by rw [hins]; simp)
        let gNew : Gate := ⟨GateOp.or, [a, b]⟩
        refine ⟨gs' ++ [gNew], fun u => if u = m + gs.length then some (m + gs'.length) else live u,
          by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_, ?_⟩
        · intro j hj v hv
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < gs'.length
          · have hgat : gateAt ⟨gs' ++ [gNew], 0⟩ j = gateAt ⟨gs', 0⟩ j := by
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
            rw [hgat] at hv
            exact hrb j hjlt v hv
          · have hjeq : j = gs'.length := by omega
            subst hjeq
            have hgat : gateAt ⟨gs' ++ [gNew], 0⟩ gs'.length = gNew := by
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hgat] at hv
            simp only [gNew, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> omega
        · intro g' hg'
          simp only [List.mem_append, List.mem_singleton] at hg'
          rcases hg' with h1 | rfl
          · exact hor' g' h1
          · exact ⟨rfl, by simp [gNew]⟩
        · intro u hu w' hl
          simp only [List.length_append, List.length_singleton] at hu ⊢
          by_cases heq : u = m + gs.length
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hl; omega
          · simp only [heq, ↓reduceIte] at hl
            have := hlt u (by omega) w' hl; omega
        · intro inp hinp u hu
          rw [List.foldl_append, List.foldl_append]
          dsimp only [List.foldl]
          have hstep'_len : (gs'.foldl stepWires inp).length = m + gs'.length := by
            rw [(foldl_step_len_prefix gs' inp).1, hinp]
          by_cases heq : u = m + gs.length
          · subst heq
            simp only [↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            dsimp only [stepWires]
            rw [← hstep_len inp hinp, List.getElem?_append_right (le_refl _),
              ← hstep'_len, List.getElem?_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hins_eval inp hinp, hins]
            simp [gNew, GateOp.eval]
          · simp only [heq, ↓reduceIte]
            have hu' : u < m + gs.length := by simp only [List.length_append, List.length_singleton] at hu; omega
            have hpref1 : (stepWires (gs.foldl stepWires inp) g).getD u false =
                (gs.foldl stepWires inp).getD u false := by
              simp only [stepWires, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by rw [hstep_len inp hinp]; exact hu')]
            have he := hev inp hinp u hu'
            cases hlv : live u with
            | none =>
              rw [hlv] at he
              dsimp only
              rw [hpref1, he]
            | some w' =>
              rw [hlv] at he
              dsimp only
              have hw'lt : w' < m + gs'.length := hlt u hu' w' hlv
              have hpref2 : (stepWires (gs'.foldl stepWires inp) gNew).getD w' false =
                  (gs'.foldl stepWires inp).getD w' false := by
                simp only [stepWires, List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by rw [hstep'_len]; exact hw'lt)]
              rw [hpref1, hpref2, he]

lemma normalize_dec {r s : Nat} (hr : 0 < r) (hdec : decPred r s) :
    ∃ D : Circuit, D.size ≤ s ∧ ReadsBack (2 * r) D ∧
      (∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ x : Fin (2 ^ r), ∃ w < 2 * r + D.size, ∀ i : Fin (2 * r),
        (D.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
          (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) := by
  rcases hdec with ⟨C, hC_sz, hC_or, hC_ev⟩
  rcases normalize_or_circuit (2 * r) C.gates hC_or with ⟨gs', live, hlen, hrb, hor', hlt, hev⟩
  refine ⟨⟨gs', 0⟩, le_trans hlen hC_sz, hrb, hor', fun x => ?_⟩
  rcases hC_ev x with ⟨w, hw⟩
  have hw_lt : w < 2 * r + C.gates.length := by
    by_contra hge
    let i0 : Fin (2 * r) := ⟨if x.val.testBit 0 then 1 else 0, by split_ifs <;> omega⟩
    have h1 := hw i0
    have hwl : (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i0)))).length =
        2 * r + C.gates.length := by rw [wires_len]; simp
    have hnone : (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i0))))[w]? = none :=
      List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h1
    dsimp only [i0] at h1
    cases hx0 : x.val.testBit 0 <;> simp [hx0] at h1
  cases hlw : live w with
  | none =>
    exfalso
    let i0 : Fin (2 * r) := ⟨if x.val.testBit 0 then 1 else 0, by split_ifs <;> omega⟩
    have h1 := hw i0
    have h2 := hev (List.ofFn (fun h : Fin (2 * r) => decide (h = i0))) (by simp) w hw_lt
    rw [hlw] at h2
    change (C.gates.foldl stepWires _).getD w false = _ at h1
    rw [h2] at h1
    dsimp only [i0] at h1
    cases hx0 : x.val.testBit 0 <;> simp [hx0] at h1
  | some w' =>
    refine ⟨w', hlt w hw_lt w' hlw, fun i => ?_⟩
    have h1 := hw i
    have h2 := hev (List.ofFn (fun h : Fin (2 * r) => decide (h = i))) (by simp) w hw_lt
    rw [hlw] at h2
    exact h2.symm.trans h1

lemma two_pow_add_le_two_pow_sum {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h1 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  rw [pow_add]
  nlinarith

lemma tree_charge (F : Nat → Nat) (hF0 : F 0 = 0) (hF1 : F 1 = 0)
    (hFsplit : ∀ a b, F (a + b) ≤ F a + F b + 2 ^ (a + b))
    (k : Nat) (D : Circuit)
    (hrb : ReadsBack (2 * k) D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ (u : Nat), u < 2 * k + D.gates.length →
      ∀ A : Finset (Fin (2 * k)), A ⊆ wireSet (2 * k) D u →
        ∃ wt : Nat → Nat,
          F A.card ≤ (Finset.Ico (2 * k) (2 * k + D.gates.length)).sum wt ∧
          (∀ g, 0 < wt g → 2 * k ≤ g ∧ g ≤ u ∧ wireSet (2 * k) D g ⊆ wireSet (2 * k) D u) ∧
          ∀ g, wt g ≤ if (A ∩ wireSet (2 * k) D g).card = 0 then 0 else 2 ^ (A ∩ wireSet (2 * k) D g).card := by
  set G := Finset.Ico (2 * k) (2 * k + D.gates.length)
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu A hA
    by_cases hle1 : A.card ≤ 1
    · refine ⟨fun _ => 0, ?_, fun _ h => by dsimp only at h; omega, fun _ => by simp⟩
      have h01 : A.card = 0 ∨ A.card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, hF0]; simp
      · rw [h1, hF1]; simp
    · have hge2 : 2 ≤ A.card := by omega
      have hge : 2 * k ≤ u := by
        by_contra hlt
        have hlt' : u < 2 * k := by omega
        have hws := wireSet_input (2 * k) D hlt'
        rw [hws] at hA
        have hcard : A.card ≤ 1 := by
          calc A.card ≤ ({⟨u, hlt'⟩} : Finset (Fin (2 * k))).card := Finset.card_le_card hA
            _ = 1 := Finset.card_singleton _
        omega
      rcases wireSet_gate (2 * k) D hrb hor hge hu with ⟨ha_lt, hb_lt, _, _, hws_eq⟩
      set a := (gateAt D (u - 2 * k)).inputs.getD 0 0
      set b := (gateAt D (u - 2 * k)).inputs.getD 1 0
      let A1 := A ∩ wireSet (2 * k) D a
      let A2 := A \ A1
      have hA1_sub : A1 ⊆ wireSet (2 * k) D a := Finset.inter_subset_right
      have hA2_sub : A2 ⊆ wireSet (2 * k) D b := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnot1⟩
        have hxu : x ∈ wireSet (2 * k) D a ∪ wireSet (2 * k) D b := by rw [← hws_eq]; exact hA hxA
        rcases Finset.mem_union.mp hxu with hxa | hxb
        · exact absurd (Finset.mem_inter.mpr ⟨hxA, hxa⟩) hxnot1
        · exact hxb
      have hdisj : Disjoint A1 A2 := Finset.disjoint_sdiff
      have hunion : A1 ∪ A2 = A := by
        ext x
        simp only [A1, A2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hcard_add : A1.card + A2.card = A.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      by_cases hA1_e : A1 = ∅
      · have hA2_eq : A2 = A := by rw [← hunion, hA1_e, Finset.empty_union]
        rw [hA2_eq] at hA2_sub
        rcases ih b hb_lt (by omega) A hA2_sub with ⟨wt2, hsum2, hsup2, hcap2⟩
        refine ⟨wt2, hsum2, fun g hg => ?_, hcap2⟩
        rcases hsup2 g hg with ⟨hg1, hg2, hg3⟩
        exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 hb_lt),
          Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_right)⟩
      · by_cases hA2_e : A2 = ∅
        · have hA1_eq : A1 = A := by rw [← hunion, hA2_e, Finset.union_empty]
          rw [hA1_eq] at hA1_sub
          rcases ih a ha_lt (by omega) A hA1_sub with ⟨wt1, hsum1, hsup1, hcap1⟩
          refine ⟨wt1, hsum1, fun g hg => ?_, hcap1⟩
          rcases hsup1 g hg with ⟨hg1, hg2, hg3⟩
          exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 ha_lt),
            Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_left)⟩
        · rcases ih a ha_lt (by omega) A1 hA1_sub with ⟨wt1, hsum1, hsup1, hcap1⟩
          rcases ih b hb_lt (by omega) A2 hA2_sub with ⟨wt2, hsum2, hsup2, hcap2⟩
          have hwt1_u : wt1 u = 0 := by
            by_contra hne; have := (hsup1 u (by omega)).2.1; omega
          have hwt2_u : wt2 u = 0 := by
            by_contra hne; have := (hsup2 u (by omega)).2.1; omega
          let wt : Nat → Nat := fun g => if g = u then 2 ^ A.card else wt1 g + wt2 g
          have hu_mem : u ∈ G := Finset.mem_Ico.mpr ⟨hge, hu⟩
          refine ⟨wt, ?_, ?_, ?_⟩
          · have hsum_wt : G.sum wt = 2 ^ A.card + G.sum wt1 + G.sum wt2 := by
              have h1 : ∀ g ∈ G, wt g = (if g = u then 2 ^ A.card else 0) + wt1 g + wt2 g := by
                intro g _
                dsimp only [wt]
                by_cases hgu : g = u
                · subst hgu; simp [hwt1_u, hwt2_u]
                · simp [hgu]
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
              simp [hu_mem]
            rw [hsum_wt, ← hcard_add]
            have hsp := hFsplit A1.card A2.card
            omega
          · intro g hg
            dsimp only [wt] at hg
            by_cases hgu : g = u
            · subst hgu; exact ⟨hge, le_refl _, Finset.Subset.refl _⟩
            · simp only [hgu, ↓reduceIte] at hg
              by_cases h1 : 0 < wt1 g
              · rcases hsup1 g h1 with ⟨hg1, hg2, hg3⟩
                exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 ha_lt),
                  Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_left)⟩
              · have h2 : 0 < wt2 g := by omega
                rcases hsup2 g h2 with ⟨hg1, hg2, hg3⟩
                exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 hb_lt),
                  Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_right)⟩
          · intro g
            dsimp only [wt]
            by_cases hgu : g = u
            · subst hgu
              have hinter : A ∩ wireSet (2 * k) D g = A := Finset.inter_eq_left.mpr hA
              rw [hinter]
              have hne0 : A.card ≠ 0 := by omega
              simp [hne0]
            · simp only [hgu, ↓reduceIte]
              have hB_disj : Disjoint (A1 ∩ wireSet (2 * k) D g) (A2 ∩ wireSet (2 * k) D g) :=
                hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
              have hB_union : (A1 ∩ wireSet (2 * k) D g) ∪ (A2 ∩ wireSet (2 * k) D g) =
                  A ∩ wireSet (2 * k) D g := by
                rw [← Finset.union_inter_distrib_right, hunion]
              have hB_card : (A1 ∩ wireSet (2 * k) D g).card + (A2 ∩ wireSet (2 * k) D g).card =
                  (A ∩ wireSet (2 * k) D g).card := by
                rw [← Finset.card_union_of_disjoint hB_disj, hB_union]
              have hc1 := hcap1 g
              have hc2 := hcap2 g
              by_cases h1 : (A1 ∩ wireSet (2 * k) D g).card = 0 <;>
                by_cases h2 : (A2 ∩ wireSet (2 * k) D g).card = 0
              · have h0 : (A ∩ wireSet (2 * k) D g).card = 0 := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [h0, ↓reduceIte]; omega
              · have hne0 : (A ∩ wireSet (2 * k) D g).card ≠ 0 := by omega
                have heq : (A2 ∩ wireSet (2 * k) D g).card = (A ∩ wireSet (2 * k) D g).card := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [hne0, ↓reduceIte]; rw [heq] at hc2; omega
              · have hne0 : (A ∩ wireSet (2 * k) D g).card ≠ 0 := by omega
                have heq : (A1 ∩ wireSet (2 * k) D g).card = (A ∩ wireSet (2 * k) D g).card := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [hne0, ↓reduceIte]; rw [heq] at hc1; omega
              · have hne0 : (A ∩ wireSet (2 * k) D g).card ≠ 0 := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [hne0, ↓reduceIte]
                have hpow := two_pow_add_le_two_pow_sum (by omega : 1 ≤ (A1 ∩ wireSet (2 * k) D g).card)
                  (by omega : 1 ≤ (A2 ∩ wireSet (2 * k) D g).card)
                rw [hB_card] at hpow; omega

def compat {k : Nat} (S : Finset (Fin (2 * k))) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun z => ∀ l ∈ S, z ⟨l.val / 2, by have := l.isLt; omega⟩ = decide (l.val % 2 = 1))

def consistent {k : Nat} (S : Finset (Fin (2 * k))) : Prop :=
  ∀ l1 ∈ S, ∀ l2 ∈ S, l1.val / 2 = l2.val / 2 → l1 = l2

def coords {k : Nat} (S : Finset (Fin (2 * k))) : Finset (Fin k) :=
  S.image (fun l => ⟨l.val / 2, by have := l.isLt; omega⟩)

lemma coords_card_of_consistent {k : Nat} {S : Finset (Fin (2 * k))} (hc : consistent S) :
    (coords S).card = S.card := by
  apply Finset.card_image_of_injOn
  intro l1 h1 l2 h2 heq
  exact hc l1 h1 l2 h2 (congrArg Fin.val heq)

lemma card_compat_of_consistent {k : Nat} {S : Finset (Fin (2 * k))} (hc : consistent S) :
    (compat S).card = 2 ^ (k - S.card) ∧ S.card ≤ k := by
  have hcc : (coords S).card = S.card := coords_card_of_consistent hc
  have hle : S.card ≤ k := by
    rw [← hcc]
    calc (coords S).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hval_ex : ∀ j : Fin k, j ∈ coords S → ∃ l ∈ S, l.val / 2 = j.val := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨l, hlS, hlj⟩
    exact ⟨l, hlS, congrArg Fin.val hlj⟩
  let forced : Fin k → Bool := fun j =>
    if h : j ∈ coords S then decide ((Classical.choose (hval_ex j h)).val % 2 = 1) else false
  have hforced_eq : ∀ l ∈ S, forced ⟨l.val / 2, by have := l.isLt; omega⟩ = decide (l.val % 2 = 1) := by
    intro l hlS
    have hj : (⟨l.val / 2, by have := l.isLt; omega⟩ : Fin k) ∈ coords S :=
      Finset.mem_image.mpr ⟨l, hlS, rfl⟩
    simp only [forced, hj, ↓reduceDIte]
    have hspec := Classical.choose_spec (hval_ex _ hj)
    have hleq : Classical.choose (hval_ex _ hj) = l := hc _ hspec.1 l hlS hspec.2
    rw [hleq]
  let e : {z : Fin k → Bool // z ∈ compat S} ≃ ({j : Fin k // j ∉ coords S} → Bool) :=
    { toFun := fun z j => z.1 j.1
      invFun := fun f =>
        ⟨fun j => if hj : j ∈ coords S then forced j else f ⟨j, hj⟩, by
          simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and]
          intro l hlS
          have hj : (⟨l.val / 2, by have := l.isLt; omega⟩ : Fin k) ∈ coords S :=
            Finset.mem_image.mpr ⟨l, hlS, rfl⟩
          simp only [hj, ↓reduceDIte]
          exact hforced_eq l hlS⟩
      left_inv := by
        rintro ⟨z, hz⟩
        apply Subtype.ext
        funext j
        by_cases hj : j ∈ coords S
        · simp only [hj, ↓reduceDIte]
          rcases hval_ex j hj with ⟨l, hlS, hlj⟩
          have hj_eq : j = ⟨l.val / 2, by have := l.isLt; omega⟩ := Fin.ext hlj.symm
          rw [hj_eq, hforced_eq l hlS]
          exact ((Finset.mem_filter.mp hz).2 l hlS).symm
        · simp [hj]
      right_inv := by
        intro f; funext ⟨j, hj⟩; simp [hj] }
  have hcard_sub : (compat S).card = Fintype.card {z : Fin k → Bool // z ∈ compat S} :=
    (Fintype.card_coe (compat S)).symm
  rw [hcard_sub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  have hfree : Fintype.card {j : Fin k // j ∉ coords S} = k - S.card := by
    have h1 : Fintype.card {j : Fin k // j ∉ coords S} = (Finset.univ \ coords S).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
          invFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_sdiff.mp hj).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcc]
  rw [hfree]
  exact ⟨rfl, hle⟩

def targetWord {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun l : Fin (2 * k) =>
    ∃ j ∈ keep b i, l.val = 2 * j.val + (if code i j then 1 else 0))

lemma targetWord_consistent {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) :
    consistent (targetWord code keep b i) := by
  intro l1 h1 l2 h2 hdiv
  rcases (Finset.mem_filter.mp h1).2 with ⟨j1, _, hj1⟩
  rcases (Finset.mem_filter.mp h2).2 with ⟨j2, _, hj2⟩
  have hj_eq : j1 = j2 := by
    apply Fin.ext
    have h1d : l1.val / 2 = j1.val := by cases hc : code i j1 <;> simp [hc] at hj1 <;> omega
    have h2d : l2.val / 2 = j2.val := by cases hc : code i j2 <;> simp [hc] at hj2 <;> omega
    omega
  subst hj_eq
  exact Fin.ext (by omega)

lemma targetWord_coords {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) :
    coords (targetWord code keep b i) = keep b i := by
  ext j
  simp only [coords, targetWord, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, ⟨j', hj', hlv⟩, hjeq⟩
    have hj_eq : j' = j := by
      have h1 : l.val / 2 = j'.val := by cases hc : code i j' <;> simp [hc] at hlv <;> omega
      have h2 : l.val / 2 = j.val := congrArg Fin.val hjeq
      exact Fin.ext (by omega)
    exact hj_eq ▸ hj'
  · intro hj
    let l : Fin (2 * k) := ⟨2 * j.val + (if code i j then 1 else 0), by
      have := j.isLt; cases code i j <;> dsimp <;> omega⟩
    refine ⟨l, ⟨j, hj, rfl⟩, ?_⟩
    apply Fin.ext; dsimp only [l]; cases code i j <;> dsimp <;> omega

lemma targetWord_card {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) :
    (targetWord code keep b i).card = (keep b i).card := by
  rw [← coords_card_of_consistent (targetWord_consistent code keep b i), targetWord_coords]

lemma mem_targetWord_of_mem {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) {j : Fin k} (hj : j ∈ keep b i) :
    (⟨2 * j.val + (if code i j then 1 else 0), by
      have := j.isLt; cases code i j <;> dsimp <;> omega⟩ : Fin (2 * k)) ∈ targetWord code keep b i := by
  simp only [targetWord, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, hj, rfl⟩

lemma not_targetWord_subset_of_ne {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    {i1 i2 : Fin n} (hne : i1 ≠ i2) (b1 b2 : Bool) :
    ¬ (targetWord code keep b1 i1 ⊆ targetWord code keep b2 i2) := by
  intro hsub
  cases b1 with
  | false =>
    rcases hsep i1 i2 hne with ⟨j, hj1, _, hcode⟩
    have hl := hsub (mem_targetWord_of_mem code keep false i1 hj1)
    rcases (Finset.mem_filter.mp hl).2 with ⟨j', _, hval⟩
    dsimp only at hval
    have hj_eq : j = j' := by
      apply Fin.ext
      cases hc1 : code i1 j <;> cases hc2 : code i2 j' <;> simp [hc1, hc2] at hval <;> omega
    subst hj_eq
    cases hc1 : code i1 j <;> cases hc2 : code i2 j <;> simp [hc1, hc2] at hval hcode
  | true =>
    rcases hsep i2 i1 hne.symm with ⟨j, _, hj1, hcode⟩
    have hl := hsub (mem_targetWord_of_mem code keep true i1 hj1)
    rcases (Finset.mem_filter.mp hl).2 with ⟨j', _, hval⟩
    dsimp only at hval
    have hj_eq : j = j' := by
      apply Fin.ext
      cases hc1 : code i1 j <;> cases hc2 : code i2 j' <;> simp [hc1, hc2] at hval <;> omega
    subst hj_eq
    cases hc1 : code i1 j <;> cases hc2 : code i2 j <;> simp [hc1, hc2] at hval hcode

lemma crown_charge (F : Nat → Nat) (hF0 : F 0 = 0) (hF1 : F 1 = 0)
    (hFsplit : ∀ a b, F (a + b) ≤ F a + F b + 2 ^ (a + b))
    (k n d : Nat) (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (D : Circuit) (hD_sz : D.size ≤ d) (hD_rb : ReadsBack (2 * k) D)
    (hD_or : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hD_ev : ∀ (b : Bool) (i : Fin n), ∃ w < 2 * k + D.size, ∀ l : Fin (2 * k),
      (D.wires (List.ofFn (fun h : Fin (2 * k) => decide (h = l)))).getD w false =
        decide (l ∈ targetWord code keep b i)) :
    (Finset.univ.sum (fun i : Fin n =>
      let R := keep false i
      let C := keep true i
      let r := max R.card C.card
      if R ⊆ C ∨ C ⊆ R then 2 ^ (k - r) * F r
      else 2 ^ k * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0)))) ≤ 2 ^ k * d := by
  let wOf : Bool → Fin n → Nat := fun b i => Classical.choose (hD_ev b i)
  have hw_lt : ∀ b i, wOf b i < 2 * k + D.gates.length :=
    fun b i => (Classical.choose_spec (hD_ev b i)).1
  have hw_ws : ∀ b i, wireSet (2 * k) D (wOf b i) = targetWord code keep b i := by
    intro b i; ext l
    have h1 := (Classical.choose_spec (hD_ev b i)).2 l
    have h2 := eval_wireSet (2 * k) D hD_rb hD_or (wOf b i) (hw_lt b i) l
    exact decide_eq_decide.mp (h2.symm.trans h1)
  let G := Finset.Ico (2 * k) (2 * k + D.gates.length)
  have hG_card : G.card = D.size := by simp [G, Circuit.size, Nat.card_Ico]
  let isNest : Fin n → Prop := fun i => keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i
  let Pinc : Finset (Bool × Fin n) :=
    Finset.univ.filter (fun p => ¬ isNest p.2 ∧ 2 ≤ (keep p.1 p.2).card)
  have hPinc_not_sub : ∀ p ∈ Pinc, ∀ b2 i2, p ≠ (b2, i2) →
      ¬ (targetWord code keep p.1 p.2 ⊆ targetWord code keep b2 i2) := by
    intro ⟨b1, i1⟩ hp b2 i2 hne
    rcases (Finset.mem_filter.mp hp).2 with ⟨hnotN, _⟩
    by_cases hi : i1 = i2
    · subst hi
      have hbne : b1 ≠ b2 := fun hb => hne (by subst hb; rfl)
      intro hsub
      have hkeep_sub : keep b1 i1 ⊆ keep b2 i1 := by
        rw [← targetWord_coords code keep b1 i1, ← targetWord_coords code keep b2 i1]
        exact Finset.image_subset_image hsub
      cases b1 <;> cases b2
      · exact hbne rfl
      · exact hnotN (Or.inl hkeep_sub)
      · exact hnotN (Or.inr hkeep_sub)
      · exact hbne rfl
    · exact not_targetWord_subset_of_ne code keep hsep hi b1 b2
  have hPinc_gate : ∀ p ∈ Pinc, wOf p.1 p.2 ∈ G := by
    intro p hp
    have hge2 : 2 ≤ (keep p.1 p.2).card := (Finset.mem_filter.mp hp).2.2
    have hge : 2 * k ≤ wOf p.1 p.2 := by
      by_contra hlt
      have hlt' : wOf p.1 p.2 < 2 * k := by omega
      have h1 : (wireSet (2 * k) D (wOf p.1 p.2)).card = 1 := by rw [wireSet_input (2 * k) D hlt']; simp
      rw [hw_ws, targetWord_card] at h1; omega
    exact Finset.mem_Ico.mpr ⟨hge, hw_lt p.1 p.2⟩
  have hPinc_inj : Set.InjOn (fun p : Bool × Fin n => wOf p.1 p.2) Pinc := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    by_contra hne
    have hws : targetWord code keep p1.1 p1.2 = targetWord code keep p2.1 p2.2 := by
      rw [← hw_ws, ← hw_ws, heq]
    exact hPinc_not_sub p1 hp1 p2.1 p2.2 hne (by rw [hws])
  let Ginc := Pinc.image (fun p => wOf p.1 p.2)
  have hGinc_sub : Ginc ⊆ G := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩; exact hPinc_gate p hp
  have hGinc_card : Ginc.card = Pinc.card := Finset.card_image_of_injOn hPinc_inj
  let Gnest := G \ Ginc
  have hG_split : Ginc.card + Gnest.card = G.card := by
    rw [Finset.card_sdiff_of_subset hGinc_sub]
    have hle : Ginc.card ≤ G.card := Finset.card_le_card hGinc_sub; omega
  let N := Finset.univ.filter isNest
  let Iinc := Finset.univ.filter (fun i : Fin n => ¬ isNest i)
  have hPinc_sum : Pinc.card = Iinc.sum (fun i =>
      (if 2 ≤ (keep false i).card then 1 else 0) + (if 2 ≤ (keep true i).card then 1 else 0)) := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Pinc) (t := Iinc)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i hi
    have hnotN : ¬ isNest i := (Finset.mem_filter.mp hi).2
    have hfib : Pinc.filter (fun p => p.2 = i) =
        ((Finset.univ : Finset Bool).filter (fun b => 2 ≤ (keep b i).card)).image (fun b => (b, i)) := by
      ext ⟨b, i'⟩
      simp only [Pinc, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, h2⟩, rfl⟩; exact ⟨b, h2, rfl, rfl⟩
      · rintro ⟨b', h2, rfl, rfl⟩; exact ⟨⟨hnotN, h2⟩, rfl⟩
    rw [hfib, Finset.card_image_of_injOn (fun b1 _ b2 _ h => congrArg Prod.fst h)]
    have hbool : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hbool]
    by_cases h0 : 2 ≤ (keep false i).card <;> by_cases h1 : 2 ≤ (keep true i).card <;>
      simp [h0, h1, Finset.filter_insert, Finset.filter_singleton]
  let bLong : Fin n → Bool := fun i => if keep false i ⊆ keep true i then true else false
  have hLong_sub : ∀ i ∈ N, keep false i ⊆ keep (bLong i) i ∧ keep true i ⊆ keep (bLong i) i ∧
      (keep (bLong i) i).card = max (keep false i).card (keep true i).card := by
    intro i hi
    have hN : keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i := (Finset.mem_filter.mp hi).2
    by_cases hsub : keep false i ⊆ keep true i
    · have hbl : bLong i = true := by dsimp only [bLong]; simp [hsub]
      rw [hbl]
      have hle : (keep false i).card ≤ (keep true i).card := Finset.card_le_card hsub
      exact ⟨hsub, Finset.Subset.refl _, by omega⟩
    · have hsub2 : keep true i ⊆ keep false i := hN.resolve_left hsub
      have hbl : bLong i = false := by dsimp only [bLong]; simp [hsub]
      rw [hbl]
      have hle : (keep true i).card ≤ (keep false i).card := Finset.card_le_card hsub2
      exact ⟨Finset.Subset.refl _, hsub2, by omega⟩
  let cube : Fin n → Finset (Fin k → Bool) := fun i => compat (targetWord code keep (bLong i) i)
  have hcube_card : ∀ i ∈ N, (cube i).card =
      2 ^ (k - max (keep false i).card (keep true i).card) := by
    intro i hi
    have h1 := (card_compat_of_consistent (targetWord_consistent code keep (bLong i) i)).1
    rw [targetWord_card, (hLong_sub i hi).2.2] at h1
    exact h1
  have hcube_disj : ∀ i1 ∈ N, ∀ i2 ∈ N, i1 ≠ i2 → Disjoint (cube i1) (cube i2) := by
    intro i1 hi1 i2 hi2 hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases hsep i1 i2 hne with ⟨j, hj1, hj2, hcode⟩
    have hj1' : j ∈ keep (bLong i1) i1 := (hLong_sub i1 hi1).1 hj1
    have hj2' : j ∈ keep (bLong i2) i2 := (hLong_sub i2 hi2).2.1 hj2
    have hl1 := mem_targetWord_of_mem code keep (bLong i1) i1 hj1'
    have hl2 := mem_targetWord_of_mem code keep (bLong i2) i2 hj2'
    have hz1' := (Finset.mem_filter.mp hz1).2 _ hl1
    have hz2' := (Finset.mem_filter.mp hz2).2 _ hl2
    have hidx1 : (⟨(2 * j.val + if code i1 j then 1 else 0) / 2, by
        have := j.isLt; cases code i1 j <;> dsimp <;> omega⟩ : Fin k) = j := by
      apply Fin.ext; cases code i1 j <;> dsimp <;> omega
    have hidx2 : (⟨(2 * j.val + if code i2 j then 1 else 0) / 2, by
        have := j.isLt; cases code i2 j <;> dsimp <;> omega⟩ : Fin k) = j := by
      apply Fin.ext; cases code i2 j <;> dsimp <;> omega
    dsimp only at hz1' hz2'
    rw [hidx1] at hz1'; rw [hidx2] at hz2'
    cases hc1 : code i1 j <;> cases hc2 : code i2 j <;> simp [hc1, hc2] at hz1' hz2' hcode
    · rw [hz1'] at hz2'; exact Bool.false_ne_true hz2'
    · rw [hz1'] at hz2'; exact Bool.false_ne_true hz2'.symm
  have hwt_ex : ∀ i : Fin n, ∃ wt : Nat → Nat,
      F (targetWord code keep (bLong i) i).card ≤ G.sum wt ∧
      (∀ g, 0 < wt g → 2 * k ≤ g ∧ g ≤ wOf (bLong i) i ∧
        wireSet (2 * k) D g ⊆ targetWord code keep (bLong i) i) ∧
      ∀ g, wt g ≤ if (targetWord code keep (bLong i) i ∩ wireSet (2 * k) D g).card = 0 then 0
        else 2 ^ (targetWord code keep (bLong i) i ∩ wireSet (2 * k) D g).card := by
    intro i
    have hsub : targetWord code keep (bLong i) i ⊆ wireSet (2 * k) D (wOf (bLong i) i) := by rw [hw_ws]
    rcases tree_charge F hF0 hF1 hFsplit k D hD_rb hD_or (wOf (bLong i) i) (hw_lt (bLong i) i)
      (targetWord code keep (bLong i) i) hsub with ⟨wt, h1, h2, h3⟩
    refine ⟨wt, h1, fun g hg => ?_, h3⟩
    rcases h2 g hg with ⟨ha, hb, hc⟩; rw [hw_ws] at hc; exact ⟨ha, hb, hc⟩
  let wtOf : Fin n → Nat → Nat := fun i => Classical.choose (hwt_ex i)
  have hwt_sum : ∀ i, F (targetWord code keep (bLong i) i).card ≤ G.sum (wtOf i) :=
    fun i => (Classical.choose_spec (hwt_ex i)).1
  have hwt_sup : ∀ i g, 0 < wtOf i g → 2 * k ≤ g ∧ g ≤ wOf (bLong i) i ∧
      wireSet (2 * k) D g ⊆ targetWord code keep (bLong i) i :=
    fun i => (Classical.choose_spec (hwt_ex i)).2.1
  have hwt_cap : ∀ i g, wtOf i g ≤
      if (targetWord code keep (bLong i) i ∩ wireSet (2 * k) D g).card = 0 then 0
      else 2 ^ (targetWord code keep (bLong i) i ∩ wireSet (2 * k) D g).card :=
    fun i => (Classical.choose_spec (hwt_ex i)).2.2
  have hwt_zero_inc : ∀ i ∈ N, ∀ g ∈ Ginc, wtOf i g = 0 := by
    intro i hi g hg
    by_contra hne
    have hsub := (hwt_sup i g (by omega)).2.2
    rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
    rw [hw_ws] at hsub
    have hne_p : p ≠ (bLong i, i) := by
      intro heq
      have hiN : isNest i := (Finset.mem_filter.mp hi).2
      have hnotN : ¬ isNest p.2 := (Finset.mem_filter.mp hp).2.1
      rw [heq] at hnotN; exact hnotN hiN
    exact hPinc_not_sub p hp (bLong i) i hne_p hsub
  have hwt_sum_nest : ∀ i ∈ N, F (max (keep false i).card (keep true i).card) ≤ Gnest.sum (wtOf i) := by
    intro i hi
    have h1 := hwt_sum i
    rw [targetWord_card, (hLong_sub i hi).2.2] at h1
    have hG_eq : G.sum (wtOf i) = Gnest.sum (wtOf i) + Ginc.sum (wtOf i) := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hGinc_sub]
    have hzero : Ginc.sum (wtOf i) = 0 := Finset.sum_eq_zero (fun g hg => hwt_zero_inc i hi g hg)
    omega
  have hgate_bound : ∀ g ∈ Gnest,
      N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) ≤ 2 ^ k := by
    intro g _
    let Ng := N.filter (fun i => 0 < wtOf i g)
    have hsum_eq : N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) =
        Ng.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ N)
      intro i hi hnot
      have h0 : wtOf i g = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hi, by omega⟩)
      simp [h0]
    rw [hsum_eq]
    by_cases hNg : Ng = ∅
    · rw [hNg]; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hNg with ⟨i0, hi0⟩
      have hsub0 : wireSet (2 * k) D g ⊆ targetWord code keep (bLong i0) i0 :=
        (hwt_sup i0 g (Finset.mem_filter.mp hi0).2).2.2
      have hcons_g : consistent (wireSet (2 * k) D g) := by
        intro l1 hl1 l2 hl2
        exact targetWord_consistent code keep (bLong i0) i0 l1 (hsub0 hl1) l2 (hsub0 hl2)
      rcases card_compat_of_consistent hcons_g with ⟨hcompat_card, hcard_le_k⟩
      have hstep1 : Ng.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) ≤
          Ng.sum (fun i => (cube i).card * 2 ^ (wireSet (2 * k) D g).card) := by
        apply Finset.sum_le_sum
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiN, hpos⟩
        have hsub_i : wireSet (2 * k) D g ⊆ targetWord code keep (bLong i) i := (hwt_sup i g hpos).2.2
        have hinter : targetWord code keep (bLong i) i ∩ wireSet (2 * k) D g = wireSet (2 * k) D g :=
          Finset.inter_eq_right.mpr hsub_i
        have hcap_i := hwt_cap i g
        rw [hinter] at hcap_i
        have hwt_le : wtOf i g ≤ 2 ^ (wireSet (2 * k) D g).card := by
          split_ifs at hcap_i with hz
          · omega
          · exact hcap_i
        rw [← hcube_card i hiN]
        exact Nat.mul_le_mul_left _ hwt_le
      have hbi_sub : Ng.biUnion cube ⊆ compat (wireSet (2 * k) D g) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hzi⟩
        have hsub_i : wireSet (2 * k) D g ⊆ targetWord code keep (bLong i) i :=
          (hwt_sup i g (Finset.mem_filter.mp hi).2).2.2
        simp only [cube, compat, Finset.mem_filter, Finset.mem_univ, true_and] at hzi ⊢
        intro l hl; exact hzi l (hsub_i hl)
      have hbi_card : (Ng.biUnion cube).card = Ng.sum (fun i => (cube i).card) := by
        apply Finset.card_biUnion
        intro i1 hi1 i2 hi2 hne
        exact hcube_disj i1 (Finset.mem_filter.mp hi1).1 i2 (Finset.mem_filter.mp hi2).1 hne
      calc Ng.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g)
          ≤ Ng.sum (fun i => (cube i).card * 2 ^ (wireSet (2 * k) D g).card) := hstep1
        _ = (Ng.sum (fun i => (cube i).card)) * 2 ^ (wireSet (2 * k) D g).card := (Finset.sum_mul _ _ _).symm
        _ = (Ng.biUnion cube).card * 2 ^ (wireSet (2 * k) D g).card := by rw [hbi_card]
        _ ≤ (compat (wireSet (2 * k) D g)).card * 2 ^ (wireSet (2 * k) D g).card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hbi_sub)
        _ = 2 ^ (k - (wireSet (2 * k) D g).card) * 2 ^ (wireSet (2 * k) D g).card := by rw [hcompat_card]
        _ = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hcard_le_k]
  have hnest_total : N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
      F (max (keep false i).card (keep true i).card)) ≤ 2 ^ k * Gnest.card := by
    calc N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
            F (max (keep false i).card (keep true i).card))
        ≤ N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * Gnest.sum (wtOf i)) :=
          Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (hwt_sum_nest i hi))
      _ = N.sum (fun i => Gnest.sum (fun g =>
            2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g)) := by
          apply Finset.sum_congr rfl; intro i _; exact Finset.mul_sum _ _ _
      _ = Gnest.sum (fun g => N.sum (fun i =>
            2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g)) := Finset.sum_comm
      _ ≤ Gnest.sum (fun _ => 2 ^ k) := Finset.sum_le_sum hgate_bound
      _ = Gnest.card * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ k * Gnest.card := mul_comm _ _
  have hsplit_univ : (Finset.univ : Finset (Fin n)) = N ∪ Iinc := by
    ext i
    simp only [N, Iinc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact Classical.em (isNest i)
  have hdisj_NI : Disjoint N Iinc := by
    rw [Finset.disjoint_left]
    intro i h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit_univ, Finset.sum_union hdisj_NI]
  have hsum_N : N.sum (fun i =>
      let R := keep false i
      let C := keep true i
      let r := max R.card C.card
      if R ⊆ C ∨ C ⊆ R then 2 ^ (k - r) * F r
      else 2 ^ k * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0))) =
      N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
        F (max (keep false i).card (keep true i).card)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hN : keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i := (Finset.mem_filter.mp hi).2
    simp only [hN, ↓reduceIte]
  have hsum_I : Iinc.sum (fun i =>
      let R := keep false i
      let C := keep true i
      let r := max R.card C.card
      if R ⊆ C ∨ C ⊆ R then 2 ^ (k - r) * F r
      else 2 ^ k * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0))) =
      2 ^ k * Ginc.card := by
    rw [hGinc_card, hPinc_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hnotN : ¬ (keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i) :=
      (Finset.mem_filter.mp hi).2
    simp only [hnotN, ↓reduceIte]
  rw [hsum_N, hsum_I]
  calc N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
          F (max (keep false i).card (keep true i).card)) + 2 ^ k * Ginc.card
      ≤ 2 ^ k * Gnest.card + 2 ^ k * Ginc.card := Nat.add_le_add_right hnest_total _
    _ = 2 ^ k * (Ginc.card + Gnest.card) := by ring
    _ = 2 ^ k * D.size := by rw [hG_split, hG_card]
    _ ≤ 2 ^ k * d := Nat.mul_le_mul_left _ hD_sz

def dpF : Nat → Nat
  | 0 => 0
  | 1 => 0
  | r + 2 =>
    let opts : Finset (Fin (r + 1)) := Finset.univ
    opts.inf' Finset.univ_nonempty (fun a => dpF (a.val + 1) + dpF (r + 1 - a.val) + 2 ^ (r + 2))
termination_by r => r
decreasing_by
  all_goals have := a.isLt; omega

lemma dpF_zero : dpF 0 = 0 := by rw [dpF]
lemma dpF_one : dpF 1 = 0 := by rw [dpF]

lemma dpF_le_split {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dpF (a + b) ≤ dpF a + dpF b + 2 ^ (a + b) := by
  have hr : ∃ r, a + b = r + 2 := ⟨a + b - 2, by omega⟩
  rcases hr with ⟨r, hreq⟩
  rw [hreq, dpF]
  let idx : Fin (r + 1) := ⟨a - 1, by omega⟩
  have hle := Finset.inf'_le (s := (Finset.univ : Finset (Fin (r + 1))))
    (f := fun x : Fin (r + 1) => dpF (x.val + 1) + dpF (r + 1 - x.val) + 2 ^ (r + 2))
    (Finset.mem_univ idx)
  have h1 : idx.val + 1 = a := by dsimp only [idx]; omega
  have h2 : r + 1 - idx.val = b := by dsimp only [idx]; omega
  have h3 : dpF (idx.val + 1) + dpF (r + 1 - idx.val) + 2 ^ (r + 2) = dpF a + dpF b + 2 ^ (r + 2) := by
    rw [h1, h2]
  exact h3 ▸ hle

lemma dpF_split (a b : Nat) : dpF (a + b) ≤ dpF a + dpF b + 2 ^ (a + b) := by
  by_cases ha : a = 0
  · subst ha; simp [dpF_zero]
  · by_cases hb : b = 0
    · subst hb; simp [dpF_zero]
    · exact dpF_le_split (by omega) (by omega)

lemma dpF_exists_split {r : Nat} (hr : 2 ≤ r) :
    ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a + b = r ∧ dpF r = dpF a + dpF b + 2 ^ r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  rw [dpF]
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : Fin (m + 1) => dpF (x.val + 1) + dpF (m + 1 - x.val) + 2 ^ (m + 2)) with ⟨a, _, ha_eq⟩
  have ha := a.isLt
  exact ⟨a.val + 1, m + 1 - a.val, by omega, by omega, by omega, ha_eq⟩

lemma dpF_two : dpF 2 = 4 := by
  rcases dpF_exists_split (le_refl 2) with ⟨a, b, ha, hb, hab, heq⟩
  have ha1 : a = 1 := by omega
  have hb1 : b = 1 := by omega
  subst ha1; subst hb1
  rw [heq, dpF_one]; norm_num

lemma dpF_three : dpF 3 = 12 := by
  rcases dpF_exists_split (by omega : 2 ≤ 3) with ⟨a, b, ha, hb, hab, heq⟩
  have hcases : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [heq, dpF_one, dpF_two] <;> norm_num

lemma dpF_four : dpF 4 = 24 := by
  apply le_antisymm
  · have h := dpF_le_split (a := 2) (b := 2) (by omega) (by omega)
    rw [dpF_two] at h; norm_num at h; exact h
  · rcases dpF_exists_split (by omega : 2 ≤ 4) with ⟨a, b, ha, hb, hab, heq⟩
    have hcases : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [heq, dpF_one, dpF_three]; norm_num
    · rw [heq, dpF_two]; norm_num
    · rw [heq, dpF_three, dpF_one]; norm_num

lemma dpF_five : dpF 5 = 48 := by
  apply le_antisymm
  · have h := dpF_le_split (a := 3) (b := 2) (by omega) (by omega)
    rw [dpF_three, dpF_two] at h; norm_num at h; exact h
  · rcases dpF_exists_split (by omega : 2 ≤ 5) with ⟨a, b, ha, hb, hab, heq⟩
    have hcases : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [heq, dpF_one, dpF_four]; norm_num
    · rw [heq, dpF_two, dpF_three]; norm_num
    · rw [heq, dpF_three, dpF_two]; norm_num
    · rw [heq, dpF_four, dpF_one]; norm_num

lemma dpF_ge_pow_add_eight : ∀ r : Nat, 4 ≤ r → 2 ^ r + 8 ≤ dpF r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases hr4 : r = 4
    · subst hr4; rw [dpF_four]; norm_num
    · rcases dpF_exists_split (by omega : 2 ≤ r) with ⟨a, b, ha, hb, hab, heq⟩
      rw [heq]
      by_cases ha4 : 4 ≤ a
      · have hia := ih a (by omega) ha4
        have hpa := Nat.two_pow_pos a
        omega
      · by_cases hb4 : 4 ≤ b
        · have hib := ih b (by omega) hb4
          have hpb := Nat.two_pow_pos b
          omega
        · have hcases : (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 3) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [dpF_three, dpF_two]; omega
          · rw [dpF_two, dpF_three]; omega
          · rw [dpF_three]; omega

lemma dpF_step_le_two_mul : ∀ r : Nat, 3 ≤ r → dpF (r + 1) ≤ 2 * dpF r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases hr3 : r = 3
    · subst hr3; rw [dpF_three, dpF_four]
    · by_cases hr4 : r = 4
      · subst hr4; rw [dpF_four, dpF_five]
      · rcases dpF_exists_split (by omega : 2 ≤ r) with ⟨a, b, ha, hb, hab, heq⟩
        by_cases ha3 : 3 ≤ a
        · have h1 : dpF (a + 1) ≤ 2 * dpF a := ih a (by omega) ha3
          have h2 : dpF (r + 1) ≤ dpF (a + 1) + dpF b + 2 ^ (r + 1) := by
            have hsum : (a + 1) + b = r + 1 := by omega
            rw [← hsum]; exact dpF_le_split (by omega) hb
          have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
          omega
        · have hb3 : 3 ≤ b := by omega
          have h1 : dpF (b + 1) ≤ 2 * dpF b := ih b (by omega) hb3
          have h2 : dpF (r + 1) ≤ dpF a + dpF (b + 1) + 2 ^ (r + 1) := by
            have hsum : a + (b + 1) = r + 1 := by omega
            rw [← hsum]; exact dpF_le_split ha (by omega)
          have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
          omega

lemma dpF_le_pow_mul {r k : Nat} (hr : 3 ≤ r) (hrk : r ≤ k) :
    dpF k ≤ 2 ^ (k - r) * dpF r := by
  obtain ⟨d, rfl⟩ : ∃ d, k = r + d := ⟨k - r, by omega⟩
  clear hrk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : dpF (r + d + 1) ≤ 2 * dpF (r + d) := dpF_step_le_two_mul (r + d) (by omega)
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    calc dpF (r + (d + 1)) = dpF (r + d + 1) := by ring_nf
      _ ≤ 2 * dpF (r + d) := h1
      _ ≤ 2 * (2 ^ d * dpF r) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) * dpF r := by rw [h2]; ring

lemma dpF_le_two_mul_pow {k : Nat} (hk : 3 ≤ k) : dpF k ≤ 2 * 2 ^ k := by
  have h1 : dpF k ≤ 2 ^ (k - 3) * dpF 3 := dpF_le_pow_mul (le_refl 3) hk
  rw [dpF_three] at h1
  have h2 : 2 ^ k = 8 * 2 ^ (k - 3) := by
    calc 2 ^ k = 2 ^ (3 + (k - 3)) := by rw [Nat.add_sub_cancel' hk]
      _ = 2 ^ 3 * 2 ^ (k - 3) := pow_add 2 3 (k - 3)
      _ = 8 * 2 ^ (k - 3) := by norm_num
  omega

lemma decPred_dpF : ∀ r : Nat, 1 ≤ r → decPred r (dpF r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases hr1 : r = 1
    · subst hr1; rw [dpF_one]; exact dec_one_zero
    · rcases dpF_exists_split (by omega : 2 ≤ r) with ⟨a, b, ha, hb, hab, heq⟩
      have h1 := ih a (by omega) ha
      have h2 := ih b (by omega) hb
      rw [heq, ← hab]
      exact dec_combine ha hb h1 h2

lemma eq_dpF_of_opt {k u : Nat} (hk : 1 ≤ k) (hdec : decPred k u)
    (hmin : ∀ v, decPred k v → u ≤ v) : u = dpF k := by
  apply le_antisymm
  · exact hmin (dpF k) (decPred_dpF k hk)
  · rcases normalize_dec hk hdec with ⟨D, hD_sz, hD_rb, hD_or, hD_ev⟩
    let code : Fin (2 ^ k) → Fin k → Bool := fun x j => x.val.testBit j.val
    let keep : Bool → Fin (2 ^ k) → Finset (Fin k) := fun _ _ => Finset.univ
    have hsep : ∀ i z : Fin (2 ^ k), i ≠ z →
        ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j := by
      intro i z hne
      by_contra hall
      push Not at hall
      apply hne
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < k
      · exact hall ⟨j, hj⟩ (Finset.mem_univ _) (Finset.mem_univ _)
      · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le z.isLt hpow)]
    have hD_ev' : ∀ (b : Bool) (x : Fin (2 ^ k)), ∃ w < 2 * k + D.size, ∀ l : Fin (2 * k),
        (D.wires (List.ofFn (fun h : Fin (2 * k) => decide (h = l)))).getD w false =
          decide (l ∈ targetWord code keep b x) := by
      intro b x
      rcases hD_ev x with ⟨w, hwlt, hwev⟩
      refine ⟨w, hwlt, fun l => ?_⟩
      rw [hwev l, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, targetWord, keep, Finset.mem_filter, Finset.mem_univ,
        true_and, code]
      constructor
      · intro h
        refine ⟨⟨l.val / 2, by have := l.isLt; omega⟩, ?_⟩
        by_cases hb : x.val.testBit (l.val / 2) = true
        · rw [hb] at h
          have hmod : l.val % 2 = 1 := by
            by_contra h0; simp [h0] at h
          simp only [hb, ↓reduceIte]; omega
        · have hbf : x.val.testBit (l.val / 2) = false := Bool.eq_false_iff.mpr hb
          rw [hbf] at h
          have hmod : l.val % 2 = 0 := by
            have : ¬ (l.val % 2 = 1) := by intro h1; simp [h1] at h
            omega
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
      · rintro ⟨j, hjv⟩
        by_cases hb : x.val.testBit j.val = true
        · simp only [hb, ↓reduceIte] at hjv
          have hdiv : l.val / 2 = j.val := by omega
          have hmod : l.val % 2 = 1 := by omega
          simp [hdiv, hb, hmod]
        · have hbf : x.val.testBit j.val = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hjv
          have hdiv : l.val / 2 = j.val := by omega
          have hmod : l.val % 2 = 0 := by omega
          simp [hdiv, hbf, hmod]
    have hchg := crown_charge dpF dpF_zero dpF_one dpF_split k (2 ^ k) u code keep hsep D hD_sz
      hD_rb hD_or hD_ev'
    simp only [keep, Finset.Subset.refl, or_self, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
      max_self, Nat.sub_self, pow_zero, one_mul, Finset.sum_const, smul_eq_mul] at hchg
    exact Nat.le_of_mul_le_mul_left hchg (Nat.two_pow_pos k)

def ancSet (m : Nat) (D : Circuit) (v : Nat) : Finset Nat :=
  if v < m then {v}
  else
    let g := gateAt D (v - m)
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    if _ha : a < v then
      if _hb : b < v then insert v (ancSet m D a ∪ ancSet m D b)
      else {v}
    else {v}
termination_by v

lemma ancSet_self (m : Nat) (D : Circuit) (v : Nat) : v ∈ ancSet m D v := by
  rw [ancSet]
  dsimp only
  split_ifs <;> simp

lemma ancSet_gate (m : Nat) (D : Circuit) (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {v : Nat} (hge : m ≤ v) (hlt : v < m + D.gates.length) :
    let g := gateAt D (v - m)
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    a < v ∧ b < v ∧ ancSet m D v = insert v (ancSet m D a ∪ ancSet m D b) := by
  rcases wireSet_gate m D hrb hor hge hlt with ⟨ha, hb, _, _, _⟩
  refine ⟨ha, hb, ?_⟩
  rw [ancSet]
  have hnot : ¬ (v < m) := by omega
  simp only [hnot, ↓reduceIte, ha, hb, ↓reduceDIte]

lemma mem_ancSet_iff_mem_wireSet (m : Nat) (D : Circuit) (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ u < m + D.gates.length, ∀ i : Fin m, i.val ∈ ancSet m D u ↔ i ∈ wireSet m D u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu i
    by_cases hlt : u < m
    · rw [ancSet, wireSet_input m D hlt]
      simp [hlt, Fin.ext_iff]
    · have hge : m ≤ u := by omega
      rcases wireSet_gate m D hrb hor hge hu with ⟨ha, hb, _, _, hws⟩
      rcases ancSet_gate m D hrb hor hge hu with ⟨_, _, hanc⟩
      rw [hanc, hws]
      have hne : i.val ≠ u := by have := i.isLt; omega
      simp only [Finset.mem_insert, hne, false_or, Finset.mem_union]
      rw [ih _ ha (by omega) i, ih _ hb (by omega) i]

lemma ancSet_trans (m : Nat) (D : Circuit) (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ u < m + D.gates.length, ∀ v ∈ ancSet m D u, ancSet m D v ⊆ ancSet m D u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu v hv
    by_cases hlt : u < m
    · rw [ancSet] at hv
      simp only [hlt, ↓reduceIte, Finset.mem_singleton] at hv
      subst hv; exact Finset.Subset.refl _
    · have hge : m ≤ u := by omega
      rcases ancSet_gate m D hrb hor hge hu with ⟨ha, hb, hanc⟩
      rw [hanc, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hva | hvb
      · exact Finset.Subset.refl _
      · exact Finset.Subset.trans (ih _ ha (by omega) v hva)
          (by rw [hanc]; exact Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
      · exact Finset.Subset.trans (ih _ hb (by omega) v hvb)
          (by rw [hanc]; exact Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))

lemma ancSet_step_up (m : Nat) (D : Circuit) (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ w < m + D.gates.length, ∀ v ∈ ancSet m D w,
      w = v ∨ ∃ u ∈ Finset.Ico m (m + D.gates.length), u ∈ ancSet m D w ∧
        (v = (gateAt D (u - m)).inputs.getD 0 0 ∨ v = (gateAt D (u - m)).inputs.getD 1 0) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw v hv
    by_cases hweq : w = v
    · exact Or.inl hweq
    · right
      have hge : m ≤ w := by
        by_contra hlt
        rw [ancSet] at hv
        simp only [show w < m by omega, ↓reduceIte, Finset.mem_singleton] at hv
        exact hweq hv.symm
      rcases ancSet_gate m D hrb hor hge hw with ⟨ha, hb, hanc⟩
      set a := (gateAt D (w - m)).inputs.getD 0 0
      set b := (gateAt D (w - m)).inputs.getD 1 0
      rw [hanc, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hva | hvb
      · exact absurd rfl hweq
      · rcases ih a ha (by omega) v hva with rfl | ⟨u, huIco, huA, hup⟩
        · exact ⟨w, Finset.mem_Ico.mpr ⟨hge, hw⟩, ancSet_self m D w, Or.inl rfl⟩
        · exact ⟨u, huIco,
            (ancSet_trans m D hrb hor w hw a (by rw [hanc]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ancSet_self m D a)))) huA,
            hup⟩
      · rcases ih b hb (by omega) v hvb with rfl | ⟨u, huIco, huB, hup⟩
        · exact ⟨w, Finset.mem_Ico.mpr ⟨hge, hw⟩, ancSet_self m D w, Or.inr rfl⟩
        · exact ⟨u, huIco,
            (ancSet_trans m D hrb hor w hw b (by rw [hanc]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ancSet_self m D b)))) huB,
            hup⟩

def pushOrChain (N : Nat) (gs : List Gate) : List Nat → List Gate × Nat
  | [] => (gs, 0)
  | [w] => (gs, w)
  | w :: w' :: ws =>
    let r := pushOrChain N gs (w' :: ws)
    (r.1 ++ [⟨GateOp.or, [w, r.2]⟩], N + r.1.length)

lemma pushOrChain_spec (N : Nat) (gs : List Gate) (hrb : ReadsBack N ⟨gs, 0⟩)
    (hor : ∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ ws : List Nat, ws ≠ [] → (∀ w ∈ ws, w < N + gs.length) →
      let r := pushOrChain N gs ws
      r.1.length = gs.length + (ws.length - 1) ∧
      ReadsBack N ⟨r.1, 0⟩ ∧
      (∀ g ∈ r.1, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      r.2 < N + r.1.length ∧
      (∀ (inp : List Bool), inp.length = N → ∀ u < N + gs.length,
        (r.1.foldl stepWires inp).getD u false = (gs.foldl stepWires inp).getD u false) ∧
      ∀ (inp : List Bool), inp.length = N →
        (r.1.foldl stepWires inp).getD r.2 false =
          ws.any (fun w => (gs.foldl stepWires inp).getD w false) := by
  intro ws
  induction ws with
  | nil => intro h; exact absurd rfl h
  | cons w rest ih =>
    cases rest with
    | nil =>
      intro _ hlt
      dsimp only [pushOrChain]
      refine ⟨by simp, hrb, hor, hlt w (by simp), fun _ _ _ _ => rfl, fun _ _ => by simp⟩
    | cons w' ws' =>
      intro _ hlt
      dsimp only [pushOrChain]
      rcases ih (List.cons_ne_nil _ _) (fun v hv => hlt v (List.mem_cons_of_mem _ hv)) with
        ⟨hlen1, hrb1, hor1, hw1, hpref1, hev1⟩
      set r1 := pushOrChain N gs (w' :: ws')
      let gNew : Gate := ⟨GateOp.or, [w, r1.2]⟩
      have hw_lt : w < N + r1.1.length := by
        have := hlt w (by simp); omega
      refine ⟨by rw [List.length_append, List.length_singleton, hlen1]; simp only [List.length_cons]; omega,
        ?_, ?_, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · intro j hj v hv
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hjlt : j < r1.1.length
        · have hgat : gateAt ⟨r1.1 ++ [gNew], 0⟩ j = gateAt ⟨r1.1, 0⟩ j := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
          rw [hgat] at hv; exact hrb1 j hjlt v hv
        · have hjeq : j = r1.1.length := by omega
          subst hjeq
          have hgat : gateAt ⟨r1.1 ++ [gNew], 0⟩ r1.1.length = gNew := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hgat] at hv
          simp only [gNew, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> omega
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with h1 | rfl
        · exact hor1 g h1
        · exact ⟨rfl, by simp [gNew]⟩
      · intro inp hinp u hu
        rw [List.foldl_append]; dsimp only [List.foldl]
        have hlen_r1 : (r1.1.foldl stepWires inp).length = N + r1.1.length := by
          rw [(foldl_step_len_prefix r1.1 inp).1, hinp]
        have hp : (stepWires (r1.1.foldl stepWires inp) gNew).getD u false =
            (r1.1.foldl stepWires inp).getD u false := by
          simp only [stepWires, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega)]
        rw [hp, hpref1 inp hinp u hu]
      · intro inp hinp
        rw [List.foldl_append]; dsimp only [List.foldl]
        have hlen_r1 : (r1.1.foldl stepWires inp).length = N + r1.1.length := by
          rw [(foldl_step_len_prefix r1.1 inp).1, hinp]
        rw [List.getD_eq_getElem?_getD]
        dsimp only [stepWires]
        rw [← hlen_r1, List.getElem?_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, gNew, GateOp.eval,
          List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        rw [hpref1 inp hinp w (hlt w (by simp)), hev1 inp hinp]
        rfl

lemma transpose_or_dag (m N : Nat) (D : Circuit) (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (outW : Fin N → Nat) (hout : ∀ x : Fin N, outW x < m + D.gates.length)
    (hlive_in : ∀ i : Fin m, ∃ x : Fin N, i ∈ wireSet m D (outW x)) :
    ∃ (DT : Circuit) (inW : Fin m → Nat),
      ReadsBack N DT ∧
      (∀ g ∈ DT.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      m + DT.size ≤ N + D.size ∧
      (∀ i : Fin m, inW i < N + DT.size) ∧
      ∀ (z : List Bool), z.length = N → ∀ i : Fin m,
        (DT.wires z).getD (inW i) false =
          decide (∃ x : Fin N, z.getD x.val false = true ∧ i ∈ wireSet m D (outW x)) := by
  let Vtot := m + D.gates.length
  let sinkSet : Nat → Finset (Fin N) := fun v =>
    Finset.univ.filter (fun x : Fin N => v ∈ ancSet m D (outW x))
  let directSinks : Nat → Finset (Fin N) := fun v =>
    Finset.univ.filter (fun x : Fin N => outW x = v)
  let liveGates := (Finset.Ico m Vtot).filter (fun u => (sinkSet u).Nonempty)
  let deg : Nat → Nat := fun v =>
    (directSinks v).card +
    liveGates.sum (fun u =>
      (if (gateAt D (u - m)).inputs.getD 0 0 = v then 1 else 0) +
      (if (gateAt D (u - m)).inputs.getD 1 0 = v then 1 else 0))
  have hbuild : ∀ (t : Nat), t ≤ Vtot →
      ∃ (gs : List Gate) (wT : Nat → Nat),
        ReadsBack N ⟨gs, 0⟩ ∧
        (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        gs.length = ((Finset.Ico (Vtot - t) Vtot).filter (fun v => (sinkSet v).Nonempty)).sum (fun v => deg v - 1) ∧
        (∀ v, Vtot - t ≤ v → v < Vtot → (sinkSet v).Nonempty →
          wT v < N + gs.length ∧
          ∀ z : List Bool, z.length = N →
            (gs.foldl stepWires z).getD (wT v) false =
              decide (∃ x ∈ sinkSet v, z.getD x.val false = true)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨[], fun _ => 0, fun j hj => by simp at hj, by simp, by simp, fun v hv1 hv2 => by omega⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨gs, wT, hrb0, hor0, hlen0, hspec0⟩
      set v := Vtot - (t + 1)
      have hv_lt : v < Vtot := by omega
      have hIco_split : Finset.Ico v Vtot = insert v (Finset.Ico (Vtot - t) Vtot) := by
        ext u
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hv_not : v ∉ Finset.Ico (Vtot - t) Vtot := by simp; omega
      by_cases hv_live : (sinkSet v).Nonempty
      · let wsSink : List Nat := (directSinks v).toList.map Fin.val
        let wsL : List Nat := (liveGates.filter (fun u => (gateAt D (u - m)).inputs.getD 0 0 = v)).toList.map wT
        let wsR : List Nat := (liveGates.filter (fun u => (gateAt D (u - m)).inputs.getD 1 0 = v)).toList.map wT
        let ws : List Nat := wsSink ++ wsL ++ wsR
        have hws_len : ws.length = deg v := by
          have h1 : wsSink.length = (directSinks v).card := by simp [wsSink]
          have h2 : wsL.length = (liveGates.filter (fun u => (gateAt D (u - m)).inputs.getD 0 0 = v)).card := by
            simp [wsL]
          have h3 : wsR.length = (liveGates.filter (fun u => (gateAt D (u - m)).inputs.getD 1 0 = v)).card := by
            simp [wsR]
          have hsum_eq : liveGates.sum (fun u =>
              (if (gateAt D (u - m)).inputs.getD 0 0 = v then 1 else 0) +
              (if (gateAt D (u - m)).inputs.getD 1 0 = v then 1 else 0)) =
              (liveGates.filter (fun u => (gateAt D (u - m)).inputs.getD 0 0 = v)).card +
              (liveGates.filter (fun u => (gateAt D (u - m)).inputs.getD 1 0 = v)).card := by
            rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
            simp
          simp only [ws, List.length_append, h1, h2, h3, deg, hsum_eq, Nat.add_assoc]
        have hws_ne : ws ≠ [] := by
          rcases hv_live with ⟨x, hx⟩
          have hx_anc : v ∈ ancSet m D (outW x) := (Finset.mem_filter.mp hx).2
          rcases ancSet_step_up m D hrb hor (outW x) (hout x) v hx_anc with heq | ⟨u, huIco, huAnc, hup⟩
          · intro hemp
            have hx_in : x.val ∈ ws := by
              simp only [ws, wsSink, List.mem_append, List.mem_map, Finset.mem_toList,
                directSinks, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Or.inl (Or.inl ⟨x, heq, rfl⟩)
            rw [hemp] at hx_in; simp at hx_in
          · have hu_live : u ∈ liveGates :=
              Finset.mem_filter.mpr ⟨huIco, ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAnc⟩⟩⟩
            intro hemp
            have hu_in : wT u ∈ ws := by
              simp only [ws, wsL, wsR, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter]
              rcases hup with h0 | h1
              · exact Or.inl (Or.inr ⟨u, ⟨hu_live, h0.symm⟩, rfl⟩)
              · exact Or.inr ⟨u, ⟨hu_live, h1.symm⟩, rfl⟩
            rw [hemp] at hu_in; simp at hu_in
        have hws_lt : ∀ w ∈ ws, w < N + gs.length := by
          intro w hw
          simp only [ws, wsSink, wsL, wsR, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_filter] at hw
          rcases hw with (⟨x, _, rfl⟩ | ⟨u, ⟨huL, hu0⟩, rfl⟩) | ⟨u, ⟨huL, hu1⟩, rfl⟩
          · exact lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)
          · rcases Finset.mem_filter.mp huL with ⟨huIco, huLive⟩
            rcases Finset.mem_Ico.mp huIco with ⟨hge, hlt⟩
            have ha := (ancSet_gate m D hrb hor hge hlt).1
            rw [hu0] at ha
            exact (hspec0 u (by omega) hlt huLive).1
          · rcases Finset.mem_filter.mp huL with ⟨huIco, huLive⟩
            rcases Finset.mem_Ico.mp huIco with ⟨hge, hlt⟩
            have hb := (ancSet_gate m D hrb hor hge hlt).2.1
            rw [hu1] at hb
            exact (hspec0 u (by omega) hlt huLive).1
        rcases pushOrChain_spec N gs hrb0 hor0 ws hws_ne hws_lt with
          ⟨hlen1, hrb1, hor1, hw1, hpref1, hev1⟩
        set res := pushOrChain N gs ws
        refine ⟨res.1, fun u => if u = v then res.2 else wT u, hrb1, hor1, ?_, ?_⟩
        · have hflt : (Finset.Ico v Vtot).filter (fun u => (sinkSet u).Nonempty) =
              insert v ((Finset.Ico (Vtot - t) Vtot).filter (fun u => (sinkSet u).Nonempty)) := by
            rw [hIco_split, Finset.filter_insert, if_pos hv_live]
          have hnot_f : v ∉ (Finset.Ico (Vtot - t) Vtot).filter (fun u => (sinkSet u).Nonempty) :=
            fun h => hv_not (Finset.mem_filter.mp h).1
          rw [hflt, Finset.sum_insert hnot_f, hlen1, hlen0, hws_len]
          omega
        · intro u hu1 hu2 huLive
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte]
            refine ⟨hw1, fun z hz => ?_⟩
            rw [hev1 z hz, Bool.eq_iff_iff]
            simp only [List.any_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨w, hw_in, hw_true⟩
              simp only [ws, wsSink, wsL, wsR, List.mem_append, List.mem_map, Finset.mem_toList,
                Finset.mem_filter] at hw_in
              rcases hw_in with (⟨x, hxD, rfl⟩ | ⟨u', ⟨huL, hu0⟩, rfl⟩) | ⟨u', ⟨huL, hu1'⟩, rfl⟩
              · have hpref_x := (foldl_step_len_prefix gs z).2 x.val (by omega)
                rw [hpref_x] at hw_true
                have hox : outW x = v := (Finset.mem_filter.mp hxD).2
                exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hox ▸ ancSet_self m D v⟩, hw_true⟩
              · rcases Finset.mem_filter.mp huL with ⟨huIco, hu'Live⟩
                rcases Finset.mem_Ico.mp huIco with ⟨hge, hlt⟩
                have ha := (ancSet_gate m D hrb hor hge hlt).1
                have hanc_u' := (ancSet_gate m D hrb hor hge hlt).2.2
                rw [hu0] at ha
                rw [(hspec0 u' (by omega) hlt hu'Live).2 z hz, decide_eq_true_eq] at hw_true
                rcases hw_true with ⟨x, hxS, hzx⟩
                have hx_u' : u' ∈ ancSet m D (outW x) := (Finset.mem_filter.mp hxS).2
                have hu_in_u' : v ∈ ancSet m D u' := by
                  rw [hanc_u']
                  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hu0 ▸ ancSet_self m D _))
                exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ancSet_trans m D hrb hor (outW x) (hout x) u' hx_u' hu_in_u'⟩, hzx⟩
              · rcases Finset.mem_filter.mp huL with ⟨huIco, hu'Live⟩
                rcases Finset.mem_Ico.mp huIco with ⟨hge, hlt⟩
                have hb := (ancSet_gate m D hrb hor hge hlt).2.1
                have hanc_u' := (ancSet_gate m D hrb hor hge hlt).2.2
                rw [hu1'] at hb
                rw [(hspec0 u' (by omega) hlt hu'Live).2 z hz, decide_eq_true_eq] at hw_true
                rcases hw_true with ⟨x, hxS, hzx⟩
                have hx_u' : u' ∈ ancSet m D (outW x) := (Finset.mem_filter.mp hxS).2
                have hu_in_u' : v ∈ ancSet m D u' := by
                  rw [hanc_u']
                  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hu1' ▸ ancSet_self m D _))
                exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ancSet_trans m D hrb hor (outW x) (hout x) u' hx_u' hu_in_u'⟩, hzx⟩
            · rintro ⟨x, hxS, hzx⟩
              have hx_anc : v ∈ ancSet m D (outW x) := (Finset.mem_filter.mp hxS).2
              rcases ancSet_step_up m D hrb hor (outW x) (hout x) v hx_anc with hox | ⟨u', huIco, huAnc, hup⟩
              · refine ⟨x.val, ?_, ?_⟩
                · simp only [ws, wsSink, List.mem_append, List.mem_map, Finset.mem_toList,
                    directSinks, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact Or.inl (Or.inl ⟨x, hox, rfl⟩)
                · rw [(foldl_step_len_prefix gs z).2 x.val (by omega)]; exact hzx
              · have hu'Live : (sinkSet u').Nonempty :=
                  ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAnc⟩⟩
                have huL : u' ∈ liveGates := Finset.mem_filter.mpr ⟨huIco, hu'Live⟩
                rcases Finset.mem_Ico.mp huIco with ⟨hge, hlt⟩
                refine ⟨wT u', ?_, ?_⟩
                · simp only [ws, wsL, wsR, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter]
                  rcases hup with h0 | h1
                  · exact Or.inl (Or.inr ⟨u', ⟨huL, h0.symm⟩, rfl⟩)
                  · exact Or.inr ⟨u', ⟨huL, h1.symm⟩, rfl⟩
                · have hlt_v : v < u' := by
                    rcases ancSet_gate m D hrb hor hge hlt with ⟨ha, hb, _⟩
                    rcases hup with h0 | h1 <;> omega
                  rw [(hspec0 u' (by omega) hlt hu'Live).2 z hz, decide_eq_true_eq]
                  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAnc⟩, hzx⟩
          · simp only [huv, ↓reduceIte]
            rcases hspec0 u (by omega) hu2 huLive with ⟨hwu, hevu⟩
            refine ⟨by omega, fun z hz => ?_⟩
            rw [hpref1 z hz (wT u) hwu, hevu z hz]
      · refine ⟨gs, wT, hrb0, hor0, ?_, ?_⟩
        · have hflt : (Finset.Ico v Vtot).filter (fun u => (sinkSet u).Nonempty) =
              (Finset.Ico (Vtot - t) Vtot).filter (fun u => (sinkSet u).Nonempty) := by
            rw [hIco_split, Finset.filter_insert, if_neg hv_live]
          rw [hflt]; exact hlen0
        · intro u hu1 hu2 huLive
          have huv : u ≠ v := fun h => hv_live (h ▸ huLive)
          exact hspec0 u (by omega) hu2 huLive
  rcases hbuild Vtot (le_refl Vtot) with ⟨gs, wT, hrbT, horT, hlenT, hspecT⟩
  simp only [Nat.sub_self] at hlenT hspecT
  let allLive := (Finset.Ico 0 Vtot).filter (fun v => (sinkSet v).Nonempty)
  have hallLive_eq : allLive = Finset.range m ∪ liveGates := by
    ext v
    simp only [allLive, liveGates, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union,
      Finset.mem_range, Nat.zero_le, true_and]
    constructor
    · rintro ⟨hvlt, hvL⟩
      by_cases hvm : v < m
      · exact Or.inl hvm
      · exact Or.inr ⟨⟨by omega, hvlt⟩, hvL⟩
    · rintro (hvm | ⟨⟨_, hvlt⟩, hvL⟩)
      · refine ⟨by omega, ?_⟩
        rcases hlive_in ⟨v, hvm⟩ with ⟨x, hx⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_ancSet_iff_mem_wireSet m D hrb hor (outW x) (hout x) ⟨v, hvm⟩).mpr hx⟩⟩
      · exact ⟨hvlt, hvL⟩
  have hdisj_in_g : Disjoint (Finset.range m) liveGates := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have hm1 : v < m := Finset.mem_range.mp h1
    have hm2 : m ≤ v := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hallLive_card : allLive.card = m + liveGates.card := by
    rw [hallLive_eq, Finset.card_union_of_disjoint hdisj_in_g, Finset.card_range]
  have hdeg_pos : ∀ v ∈ allLive, 1 ≤ deg v := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨x, hx⟩
    have hx_anc : v ∈ ancSet m D (outW x) := (Finset.mem_filter.mp hx).2
    rcases ancSet_step_up m D hrb hor (outW x) (hout x) v hx_anc with hox | ⟨u, huIco, huAnc, hup⟩
    · have h1 : 0 < (directSinks v).card :=
        Finset.Nonempty.card_pos ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hox⟩⟩
      dsimp only [deg]; omega
    · have huL : u ∈ liveGates :=
        Finset.mem_filter.mpr ⟨huIco, ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAnc⟩⟩⟩
      have h1 : 1 ≤ liveGates.sum (fun u =>
          (if (gateAt D (u - m)).inputs.getD 0 0 = v then 1 else 0) +
          (if (gateAt D (u - m)).inputs.getD 1 0 = v then 1 else 0)) := by
        have hle := Finset.single_le_sum (f := fun u =>
            (if (gateAt D (u - m)).inputs.getD 0 0 = v then 1 else 0) +
            (if (gateAt D (u - m)).inputs.getD 1 0 = v then 1 else 0))
          (fun _ _ => Nat.zero_le _) huL
        rcases hup with h0 | h1
        · rw [← h0] at hle; simp only [↓reduceIte] at hle; omega
        · rw [← h1] at hle; simp only [↓reduceIte] at hle; omega
      dsimp only [deg]; omega
  have hsum_deg : allLive.sum deg = N + 2 * liveGates.card := by
    have h1 : allLive.sum (fun v => (directSinks v).card) = N := by
      have hmap : ∀ x ∈ (Finset.univ : Finset (Fin N)), outW x ∈ allLive := by
        intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hout x⟩,
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ancSet_self m D (outW x)⟩⟩⟩
      have hfib := Finset.card_eq_sum_card_fiberwise (f := outW) (s := Finset.univ) (t := allLive) hmap
      simpa [directSinks] using hfib.symm
    have h2 : allLive.sum (fun v => liveGates.sum (fun u =>
        (if (gateAt D (u - m)).inputs.getD 0 0 = v then 1 else 0) +
        (if (gateAt D (u - m)).inputs.getD 1 0 = v then 1 else 0))) = 2 * liveGates.card := by
      rw [Finset.sum_comm]
      have hconst : ∀ u ∈ liveGates, allLive.sum (fun v =>
          (if (gateAt D (u - m)).inputs.getD 0 0 = v then 1 else 0) +
          (if (gateAt D (u - m)).inputs.getD 1 0 = v then 1 else 0)) = 2 := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huIco, ⟨x, hx⟩⟩
        rcases Finset.mem_Ico.mp huIco with ⟨hge, hlt⟩
        rcases ancSet_gate m D hrb hor hge hlt with ⟨ha, hb, hanc⟩
        have hx_u : u ∈ ancSet m D (outW x) := (Finset.mem_filter.mp hx).2
        have ha_live : (gateAt D (u - m)).inputs.getD 0 0 ∈ allLive := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, ⟨x, ?_⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ancSet_trans m D hrb hor (outW x) (hout x) u hx_u
              (by rw [hanc]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ancSet_self m D _)))⟩
        have hb_live : (gateAt D (u - m)).inputs.getD 1 0 ∈ allLive := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, ⟨x, ?_⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ancSet_trans m D hrb hor (outW x) (hout x) u hx_u
              (by rw [hanc]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ancSet_self m D _)))⟩
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp only [ha_live, hb_live, ↓reduceIte]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [deg]
    rw [Finset.sum_add_distrib, h1, h2]
  have hlen_plus : gs.length + allLive.card = allLive.sum deg := by
    rw [hlenT]
    have h1 : allLive.sum (fun v => deg v - 1) + allLive.card =
        allLive.sum (fun v => (deg v - 1) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1]
    apply Finset.sum_congr rfl
    intro v hv
    have := hdeg_pos v hv; omega
  have hliveG_le : liveGates.card ≤ D.gates.length := by
    calc liveGates.card ≤ (Finset.Ico m Vtot).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = D.gates.length := by simp [Vtot, Nat.card_Ico]
  refine ⟨⟨gs, 0⟩, fun i => wT i.val, hrbT, horT, ?_, ?_, ?_⟩
  · simp only [Circuit.size]
    omega
  · intro i
    have hiL : (sinkSet i.val).Nonempty := by
      rcases hlive_in i with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_ancSet_iff_mem_wireSet m D hrb hor (outW x) (hout x) i).mpr hx⟩⟩
    exact (hspecT i.val (Nat.zero_le _) (by have := i.isLt; omega) hiL).1
  · intro z hz i
    have hiL : (sinkSet i.val).Nonempty := by
      rcases hlive_in i with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_ancSet_iff_mem_wireSet m D hrb hor (outW x) (hout x) i).mpr hx⟩⟩
    have h1 := (hspecT i.val (Nat.zero_le _) (by have := i.isLt; omega) hiL).2 z hz
    change (gs.foldl stepWires z).getD (wT i.val) false = _
    rw [h1]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨x, hxS, hzx⟩
      exact ⟨x, hzx, (mem_ancSet_iff_mem_wireSet m D hrb hor (outW x) (hout x) i).mp
        (Finset.mem_filter.mp hxS).2⟩
    · rintro ⟨x, hzx, hxW⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_ancSet_iff_mem_wireSet m D hrb hor (outW x) (hout x) i).mpr hxW⟩, hzx⟩

lemma top_or_card_bound (q : Nat) (gs : List Gate) (base : Nat)
    (hrb : ∀ (j : Nat) (hj : j < gs.length), ∀ w ∈ (gs[j]'hj).inputs, base ≤ w ∧ w < base + q + j)
    (hor : ∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ (f : Nat → Finset (Fin q)),
      (∀ t : Fin q, f (base + t.val) = {t}) →
      (∀ (j : Nat) (hj : j < gs.length),
        f (base + q + j) = f ((gs[j]'hj).inputs.getD 0 0) ∪ f ((gs[j]'hj).inputs.getD 1 0)) →
      ∀ w, base ≤ w → w < base + q + gs.length → (f w).card ≤ gs.length + 1 := by
  intro f hbase hstep w hw1 hw2
  have hpart : ∀ (t : Nat), t ≤ gs.length →
      ∃ P : Finset (Finset (Fin q)),
        (∀ B ∈ P, B.Nonempty) ∧
        (∀ B1 ∈ P, ∀ B2 ∈ P, B1 ≠ B2 → Disjoint B1 B2) ∧
        (∀ x : Fin q, ∃ B ∈ P, x ∈ B) ∧
        q ≤ P.card + t ∧
        ∀ u, base ≤ u → u < base + q + t → ∃ B ∈ P, f u ⊆ B := by
    intro t
    induction t with
    | zero =>
      intro _
      let P : Finset (Finset (Fin q)) := Finset.univ.image (fun x : Fin q => {x})
      refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
      · intro B hB; rcases Finset.mem_image.mp hB with ⟨x, _, rfl⟩; exact ⟨x, by simp⟩
      · intro B1 h1 B2 h2 hne
        rcases Finset.mem_image.mp h1 with ⟨x1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x2, _, rfl⟩
        have hxne : x1 ≠ x2 := fun h => hne (by rw [h])
        simp [hxne]
      · intro x; exact ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, by simp⟩
      · have hcard : P.card = q := by
          rw [Finset.card_image_of_injOn (fun x1 _ x2 _ h => Finset.singleton_injective h)]
          simp
        omega
      · intro u hu1 hu2
        let x : Fin q := ⟨u - base, by omega⟩
        have hu_eq : u = base + x.val := by dsimp only [x]; omega
        rw [hu_eq, hbase x]
        exact ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, Finset.Subset.refl _⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨P, hPne, hPdisj, hPcov, hPcard, hPwire⟩
      have hgt : t < gs.length := by omega
      rcases hor (gs[t]'hgt) (List.getElem_mem hgt) with ⟨_, hlen2⟩
      rcases List.length_eq_two.mp hlen2 with ⟨a0, b0, hlist⟩
      have ha_eq : (gs[t]'hgt).inputs.getD 0 0 = a0 := by simp [hlist]
      have hb_eq : (gs[t]'hgt).inputs.getD 1 0 = b0 := by simp [hlist]
      have ha_b := hrb t hgt a0 (by rw [hlist]; simp)
      have hb_b := hrb t hgt b0 (by rw [hlist]; simp)
      rcases hPwire a0 ha_b.1 ha_b.2 with ⟨Ba, hBaP, hfa⟩
      rcases hPwire b0 hb_b.1 hb_b.2 with ⟨Bb, hBbP, hfb⟩
      by_cases hBab : Ba = Bb
      · refine ⟨P, hPne, hPdisj, hPcov, by omega, fun u hu1 hu2 => ?_⟩
        by_cases hult : u < base + q + t
        · exact hPwire u hu1 hult
        · have hueq : u = base + q + t := by omega
          subst hueq
          refine ⟨Ba, hBaP, ?_⟩
          rw [hstep t hgt, ha_eq, hb_eq]
          exact Finset.union_subset hfa (hBab ▸ hfb)
      · let P' := insert (Ba ∪ Bb) ((P.erase Ba).erase Bb)
        have hBa_er : Ba ∉ (P.erase Ba).erase Bb := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hBb_er : Bb ∉ (P.erase Ba).erase Bb := fun h => (Finset.mem_erase.mp h).1 rfl
        have hU_not : Ba ∪ Bb ∉ (P.erase Ba).erase Bb := by
          intro hmem
          have hmemP : Ba ∪ Bb ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
          have hne_a : Ba ∪ Bb ≠ Ba := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 h
          have hdisj := hPdisj (Ba ∪ Bb) hmemP Ba hBaP hne_a
          rcases hPne Ba hBaP with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj (Finset.mem_union_left _ hx) hx
        have hP'_card : P'.card + 1 = P.card := by
          have h1 : (P.erase Ba).card + 1 = P.card := by
            have := Finset.card_erase_of_mem hBaP
            have hpos : 0 < P.card := Finset.Nonempty.card_pos ⟨Ba, hBaP⟩
            omega
          have hBb_in : Bb ∈ P.erase Ba := Finset.mem_erase.mpr ⟨Ne.symm hBab, hBbP⟩
          have h2 : ((P.erase Ba).erase Bb).card + 1 = (P.erase Ba).card := by
            have := Finset.card_erase_of_mem hBb_in
            have hpos : 0 < (P.erase Ba).card := Finset.Nonempty.card_pos ⟨Bb, hBb_in⟩
            omega
          rw [Finset.card_insert_of_notMem hU_not]
          omega
        refine ⟨P', ?_, ?_, ?_, by omega, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB'
          · rcases hPne Ba hBaP with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left _ hx⟩
          · exact hPne B (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
        · intro B1 h1 B2 h2 hne
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
            rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · have h2P : B2 ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2')
            have h2a : B2 ≠ Ba := (Finset.mem_erase.mp (Finset.mem_erase.mp h2').2).1
            have h2b : B2 ≠ Bb := (Finset.mem_erase.mp h2').1
            exact Finset.disjoint_union_left.mpr ⟨hPdisj Ba hBaP B2 h2P h2a.symm, hPdisj Bb hBbP B2 h2P h2b.symm⟩
          · have h1P : B1 ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1')
            have h1a : B1 ≠ Ba := (Finset.mem_erase.mp (Finset.mem_erase.mp h1').2).1
            have h1b : B1 ≠ Bb := (Finset.mem_erase.mp h1').1
            exact Finset.disjoint_union_right.mpr ⟨hPdisj B1 h1P Ba hBaP h1a, hPdisj B1 h1P Bb hBbP h1b⟩
          · exact hPdisj B1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1'))
              B2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2')) hne
        · intro x
          rcases hPcov x with ⟨B, hBP, hxB⟩
          by_cases hBa : B = Ba
          · exact ⟨Ba ∪ Bb, Finset.mem_insert_self _ _, Finset.mem_union_left _ (hBa ▸ hxB)⟩
          · by_cases hBb : B = Bb
            · exact ⟨Ba ∪ Bb, Finset.mem_insert_self _ _, Finset.mem_union_right _ (hBb ▸ hxB)⟩
            · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBb, Finset.mem_erase.mpr ⟨hBa, hBP⟩⟩), hxB⟩
        · intro u hu1 hu2
          by_cases hult : u < base + q + t
          · rcases hPwire u hu1 hult with ⟨B, hBP, hfu⟩
            by_cases hBa : B = Ba
            · exact ⟨Ba ∪ Bb, Finset.mem_insert_self _ _, Finset.Subset.trans hfu (hBa ▸ Finset.subset_union_left)⟩
            · by_cases hBb : B = Bb
              · exact ⟨Ba ∪ Bb, Finset.mem_insert_self _ _, Finset.Subset.trans hfu (hBb ▸ Finset.subset_union_right)⟩
              · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBb, Finset.mem_erase.mpr ⟨hBa, hBP⟩⟩), hfu⟩
          · have hueq : u = base + q + t := by omega
            subst hueq
            refine ⟨Ba ∪ Bb, Finset.mem_insert_self _ _, ?_⟩
            rw [hstep t hgt, ha_eq, hb_eq]
            exact Finset.union_subset (Finset.Subset.trans hfa Finset.subset_union_left)
              (Finset.Subset.trans hfb Finset.subset_union_right)
  rcases hpart gs.length (le_refl _) with ⟨P, hPne, hPdisj, hPcov, hPcard, hPwire⟩
  rcases hPwire w hw1 hw2 with ⟨Bw, hBwP, hfw⟩
  have hsum_card : P.sum Finset.card = q := by
    have hbi : P.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact hPcov x
    have h1 := Finset.card_biUnion (s := P) (t := id) (fun B1 h1 B2 h2 hne => hPdisj B1 h1 B2 h2 hne)
    rw [hbi] at h1
    simpa using h1.symm
  have hge_other : (P.erase Bw).card ≤ (P.erase Bw).sum Finset.card := by
    calc (P.erase Bw).card = (P.erase Bw).sum (fun _ => 1) := by simp
      _ ≤ (P.erase Bw).sum Finset.card :=
          Finset.sum_le_sum (fun B hB => Finset.Nonempty.card_pos (hPne B (Finset.mem_of_mem_erase hB)))
  have hsplit_sum : Bw.card + (P.erase Bw).sum Finset.card = q := by
    rw [Finset.add_sum_erase _ _ hBwP, hsum_card]
  have hsplit_card : 1 + (P.erase Bw).card = P.card := by
    have := Finset.card_erase_of_mem hBwP
    have hpos : 0 < P.card := Finset.Nonempty.card_pos ⟨Bw, hBwP⟩
    omega
  have hfw_le : (f w).card ≤ Bw.card := Finset.card_le_card hfw
  omega

def layerPred (n k s : Nat) : Prop :=
  ∃ (C : Circuit) (p q : Nat),
    C.size ≤ s ∧ 0 < q ∧ q ≤ k ∧ p + q ≤ C.size ∧
    n + n + p ≤ C.output ∧ C.output < n + n + C.size ∧
    ReadsBack (n + n) C ∧
    (∀ j < C.size,
      let g := gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = GateOp.or
       else if j < p + q then g.op = GateOp.and ∧ ∀ w ∈ g.inputs, w < n + n + p
       else g.op = GateOp.or ∧ ∀ w ∈ g.inputs, n + n + p ≤ w)) ∧
    ∀ i j : Fin n, C.eval (oneEach i j) = decide (i ≠ j)

def layerAndSet (n p q : Nat) (C : Circuit) (w : Nat) : Finset (Fin q) :=
  let base := n + n + p
  if h : base ≤ w then
    if hlt : w < base + q then {⟨w - base, by omega⟩}
    else
      let g := gateAt C (w - (n + n))
      let a := g.inputs.getD 0 0
      let b := g.inputs.getD 1 0
      if _ha : a < w then
        if _hb : b < w then layerAndSet n p q C a ∪ layerAndSet n p q C b
        else ∅
      else ∅
  else ∅
termination_by w

lemma layer_lower {k h u s : Nat} (hk : 4 ≤ k) (hu : u = dpF k)
    (hh : h * (u - 2 ^ k) < 2 ^ k) (hlay : layerPred (2 ^ k - h) k s) :
    2 * (2 ^ k - h) + u ≤ s + h + 1 := by
  have hu_ge : 2 ^ k + 8 ≤ u := by rw [hu]; exact dpF_ge_pow_add_eight k hk
  have h2k_ge16 : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have h8h : 8 * h < 2 ^ k := by
    have h1 : h * 8 ≤ h * (u - 2 ^ k) := Nat.mul_le_mul_left h (by omega)
    omega
  set n := 2 ^ k - h
  have hn_gt_half : 2 ^ (k - 1) < n := by
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  have hn_ge2 : 2 ≤ n := by omega
  rcases hlay with ⟨C, p, q, hC_sz, hq_pos, hq_le, hpq_le, hout_ge, hout_lt, hrb, hgates, heval⟩
  have hC_sz_eq : C.size = C.gates.length := rfl
  let C1 : Circuit := ⟨C.gates.take p, 0⟩
  have hC1_len : C1.gates.length = p := List.length_take_of_le (by omega)
  have hC1_rb : ReadsBack (n + n) C1 := by
    intro j hj v hv
    rw [hC1_len] at hj
    have hj_take : j < (C.gates.take p).length := by rw [List.length_take_of_le (by omega)]; exact hj
    have hgat : gateAt C1 j = gateAt C j := by
      simp only [C1, gateAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj_take,
        List.getElem?_eq_getElem (by omega : j < C.gates.length),
        List.getElem_take, Option.getD_some]
    rw [hgat] at hv
    exact hrb j (by omega) v hv
  have hC1_or : ∀ g ∈ C1.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
    have hjp : j < p := by rw [hC1_len] at hj; exact hj
    have hg_spec := hgates j (by omega)
    have hgat : gateAt C j = C1.gates[j]'hj := by
      simp only [C1, gateAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : j < C.gates.length), List.getElem_take, Option.getD_some]
    rw [hgat] at hg_spec
    simp only [hjp, ↓reduceIte] at hg_spec
    exact ⟨hg_spec.2, hg_spec.1⟩
  have hC_prefix_C1 : ∀ (inp : List Bool), inp.length = n + n → ∀ w < n + n + p,
      (C.wires inp).getD w false = (C1.wires inp).getD w false := by
    intro inp hinp w hw
    have hsplit : C.gates = C.gates.take p ++ C.gates.drop p := (List.take_append_drop p C.gates).symm
    have hcw : C.wires inp = (C.gates.drop p).foldl stepWires (C1.wires inp) := by
      change C.gates.foldl stepWires inp = _
      conv_lhs => rw [hsplit, List.foldl_append]
      rfl
    have hlen1 : (C1.wires inp).length = n + n + p := by rw [wires_len, hinp, hC1_len]
    rw [hcw, (foldl_step_len_prefix (C.gates.drop p) (C1.wires inp)).2 w (by omega)]
  let base := n + n + p
  let gsTop := C.gates.drop (p + q)
  have htop_len : gsTop.length = C.gates.length - (p + q) := List.length_drop
  let andSet : Nat → Finset (Fin q) := layerAndSet n p q C
  have handSet_base : ∀ t : Fin q, andSet (base + t.val) = {t} := by
    intro t
    dsimp only [andSet]
    rw [layerAndSet]
    have h1 : n + n + p ≤ base + t.val := Nat.le_add_right _ _
    have h2 : base + t.val < n + n + p + q := by have := t.isLt; dsimp only [base]; omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only [base]; omega
  have handSet_step : ∀ (j : Nat) (hj : j < gsTop.length),
      let w := base + q + j
      let g := gsTop[j]'hj
      let a := g.inputs.getD 0 0
      let b := g.inputs.getD 1 0
      base ≤ a ∧ a < w ∧ base ≤ b ∧ b < w ∧ g.op = GateOp.or ∧ g.inputs = [a, b] ∧
      andSet w = andSet a ∪ andSet b := by
    intro j hj
    have hjC : p + q + j < C.gates.length := by rw [htop_len] at hj; omega
    have hg_eq : gsTop[j]'hj = gateAt C (p + q + j) := by
      simp only [gsTop, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC,
        Option.getD_some, List.getElem_drop]
    have hspec := hgates (p + q + j) hjC
    have hnot1 : ¬ (p + q + j < p) := by omega
    have hnot2 : ¬ (p + q + j < p + q) := by omega
    simp only [hnot1, hnot2, ↓reduceIte] at hspec
    rcases List.length_eq_two.mp hspec.1 with ⟨a0, b0, hlist⟩
    have ha_eq : (gsTop[j]'hj).inputs.getD 0 0 = a0 := by rw [hg_eq, hlist]; simp
    have hb_eq : (gsTop[j]'hj).inputs.getD 1 0 = b0 := by rw [hg_eq, hlist]; simp
    have ha_ge : base ≤ a0 := hspec.2.2 a0 (by rw [hlist]; simp)
    have hb_ge : base ≤ b0 := hspec.2.2 b0 (by rw [hlist]; simp)
    have ha_lt : a0 < base + q + j := by
      have := hrb (p + q + j) hjC a0 (by rw [hlist]; simp); dsimp only [base]; omega
    have hb_lt : b0 < base + q + j := by
      have := hrb (p + q + j) hjC b0 (by rw [hlist]; simp); dsimp only [base]; omega
    dsimp only
    rw [ha_eq, hb_eq]
    refine ⟨ha_ge, ha_lt, hb_ge, hb_lt, by rw [hg_eq]; exact hspec.2.1, by rw [hg_eq]; exact hlist, ?_⟩
    dsimp only [andSet]
    rw [layerAndSet]
    have h1 : n + n + p ≤ base + q + j := by dsimp only [base]; omega
    have h2 : ¬ (base + q + j < n + n + p + q) := by dsimp only [base]; omega
    have hsub : base + q + j - (n + n) = p + q + j := by dsimp only [base]; omega
    simp only [h1, h2, ↓reduceDIte, hsub, ← hg_eq, ha_eq, hb_eq, ha_lt, hb_lt]
  have handSet_eval : ∀ (inp : List Bool), inp.length = n + n →
      ∀ w, base ≤ w → w < n + n + C.gates.length →
        (C.wires inp).getD w false =
          decide (∃ t ∈ andSet w, (C.wires inp).getD (base + t.val) false = true) := by
    intro inp hinp w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw1 hw2
      by_cases hlt : w < base + q
      · let t : Fin q := ⟨w - base, by omega⟩
        have hw_eq : w = base + t.val := by dsimp only [t]; omega
        rw [hw_eq, handSet_base t]
        simp only [Finset.mem_singleton, exists_eq_left]
        cases (C.wires inp).getD (base + t.val) false <;> rfl
      · set j := w - (base + q)
        have hj : j < gsTop.length := by rw [htop_len]; dsimp only [j, base]; omega
        have hw_eq : w = base + q + j := by dsimp only [j]; omega
        have hstep := handSet_step j hj
        rcases hstep with ⟨ha_ge, ha_lt, hb_ge, hb_lt, hop, hin, hand⟩
        set a := (gsTop[j]'hj).inputs.getD 0 0
        set b := (gsTop[j]'hj).inputs.getD 1 0
        have hjC : p + q + j < C.gates.length := by rw [htop_len] at hj; omega
        have hg_eq : gateAt C (p + q + j) = gsTop[j]'hj := by
          simp only [gsTop, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC,
            Option.getD_some, List.getElem_drop]
        have hread : ∀ v ∈ (gateAt C (p + q + j)).inputs, v < inp.length + (p + q + j) := by
          intro v hv; have := hrb (p + q + j) hjC v hv; omega
        have hw_pos : w = inp.length + (p + q + j) := by dsimp only [base] at hw_eq; omega
        rw [hw_pos, wires_getD_gate C inp (p + q + j) hjC hread, hg_eq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
          Bool.or_false]
        rw [ih a (by omega) ha_ge (by omega), ih b (by omega) hb_ge (by omega),
          ← hw_pos, hw_eq, hand, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
          · exact ⟨t, Or.inl ht, hv⟩
          · exact ⟨t, Or.inr ht, hv⟩
        · rintro ⟨t, ht | ht, hv⟩
          · exact Or.inl ⟨t, ht, hv⟩
          · exact Or.inr ⟨t, ht, hv⟩
  let Q : Finset (Fin q) := andSet C.output
  have hQ_bound : Q.card ≤ gsTop.length + 1 := by
    apply top_or_card_bound q gsTop base
    · intro j hj v hv
      have hst := handSet_step j hj
      rw [hst.2.2.2.2.2.1] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨hst.1, hst.2.1⟩
      · exact ⟨hst.2.2.1, hst.2.2.2.1⟩
    · intro g hg
      rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
      have hst := handSet_step j hj
      exact ⟨hst.2.2.2.2.1, by rw [hst.2.2.2.2.2.1]; simp⟩
    · exact handSet_base
    · intro j hj; exact (handSet_step j hj).2.2.2.2.2.2
    · exact hout_ge
    · dsimp only [base]; rw [htop_len]; omega
  have hQ_ne : Q.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h01 := heval ⟨0, by omega⟩ ⟨1, by omega⟩
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, decide_true, Circuit.eval] at h01
    have hlen_oe : (oneEach (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n)).length = n + n := by
      simp [oneEach]
    rw [handSet_eval _ hlen_oe C.output hout_ge hout_lt] at h01
    change decide (∃ t ∈ Q, _) = true at h01
    rw [decide_eq_true_eq, hemp] at h01
    simp at h01
  set q' := Q.card
  have hq'_pos : 1 ≤ q' := Finset.Nonempty.card_pos hQ_ne
  have hq'_le_q : q' ≤ q := by
    calc q' ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = q := by simp
  have hq'_le_k : q' ≤ k := le_trans hq'_le_q hq_le
  have htop_ge : p + 2 * q' ≤ C.size + 1 := by
    have h1 : q' ≤ C.gates.length - (p + q) + 1 := by rw [← htop_len]; exact hQ_bound
    simp only [Circuit.size]
    omega
  let eQ : Fin q' ≃ {t : Fin q // t ∈ Q} := (Fintype.equivFinOfCardEq (by simp [q'])).symm
  let uIn : Fin q' → Nat := fun t => (gateAt C (p + (eQ t).1.val)).inputs.getD 0 0
  let vIn : Fin q' → Nat := fun t => (gateAt C (p + (eQ t).1.val)).inputs.getD 1 0
  have huv_spec : ∀ t : Fin q',
      uIn t < n + n + p ∧ vIn t < n + n + p ∧
      (gateAt C (p + (eQ t).1.val)).op = GateOp.and ∧
      (gateAt C (p + (eQ t).1.val)).inputs = [uIn t, vIn t] := by
    intro t
    have ht_lt : (eQ t).1.val < q := (eQ t).1.isLt
    have hsp := hgates (p + (eQ t).1.val) (by omega)
    have hnot1 : ¬ (p + (eQ t).1.val < p) := by omega
    have hlt2 : p + (eQ t).1.val < p + q := by omega
    simp only [hnot1, hlt2, ↓reduceIte] at hsp
    rcases List.length_eq_two.mp hsp.1 with ⟨a0, b0, hlist⟩
    have ha : uIn t = a0 := by dsimp only [uIn]; rw [hlist]; simp
    have hb : vIn t = b0 := by dsimp only [vIn]; rw [hlist]; simp
    rw [ha, hb]
    exact ⟨hsp.2.2 a0 (by rw [hlist]; simp), hsp.2.2 b0 (by rw [hlist]; simp), hsp.2.1, hlist⟩
  have hand_eval : ∀ (t : Fin q') (i j : Fin n),
      (C.wires (oneEach i j)).getD (base + (eQ t).1.val) false =
        (decide (⟨i.val, by have := i.isLt; omega⟩ ∈ wireSet (n + n) C1 (uIn t) ∨
                 ⟨n + j.val, by have := j.isLt; omega⟩ ∈ wireSet (n + n) C1 (uIn t)) &&
         decide (⟨i.val, by have := i.isLt; omega⟩ ∈ wireSet (n + n) C1 (vIn t) ∨
                 ⟨n + j.val, by have := j.isLt; omega⟩ ∈ wireSet (n + n) C1 (vIn t))) := by
    intro t i j
    have hlen_oe : (oneEach i j).length = n + n := by simp [oneEach]
    have ht_lt : (eQ t).1.val < q := (eQ t).1.isLt
    rcases huv_spec t with ⟨hu, hv, hop, hin⟩
    have hread : ∀ w ∈ (gateAt C (p + (eQ t).1.val)).inputs, w < (oneEach i j).length + (p + (eQ t).1.val) := by
      rw [hin]; intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
    have hpos : base + (eQ t).1.val = (oneEach i j).length + (p + (eQ t).1.val) := by dsimp only [base]; omega
    rw [hpos, wires_getD_gate C (oneEach i j) (p + (eQ t).1.val) (by omega) hread, hop, hin]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
      Bool.and_true]
    rw [hC_prefix_C1 (oneEach i j) hlen_oe (uIn t) hu, hC_prefix_C1 (oneEach i j) hlen_oe (vIn t) hv,
      eval_wireSet_any (n + n) C1 hC1_rb hC1_or (uIn t) (by rw [hC1_len]; exact hu) (oneEach i j) hlen_oe,
      eval_wireSet_any (n + n) C1 hC1_rb hC1_or (vIn t) (by rw [hC1_len]; exact hv) (oneEach i j) hlen_oe]
    have hoe_true : ∀ a : Fin (n + n), (oneEach i j).getD a.val false = true ↔
        a = ⟨i.val, by have := i.isLt; omega⟩ ∨ a = ⟨n + j.val, by have := j.isLt; omega⟩ := by
      intro a
      simp only [oneEach, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp : a.val < ((List.ofFn (fun x : Fin n => decide (x = i))) ++ List.ofFn (fun y : Fin n => decide (y = j))).length),
        Option.getD_some]
      by_cases ha : a.val < n
      · rw [List.getElem_append_left (by simp; exact ha), List.getElem_ofFn, decide_eq_true_eq]
        constructor
        · intro h; left; exact Fin.ext (by simpa using congrArg Fin.val h)
        · rintro (h | h)
          · exact Fin.ext (by simpa using congrArg Fin.val h)
          · have := congrArg Fin.val h; dsimp at this; omega
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, decide_eq_true_eq]
        constructor
        · intro h; right; apply Fin.ext; have hv' := congrArg Fin.val h; dsimp at hv' ⊢; simp at hv'; omega
        · rintro (h | h)
          · have := congrArg Fin.val h; dsimp at this; omega
          · apply Fin.ext; have hv' := congrArg Fin.val h; dsimp at hv' ⊢; simp; omega
    congr 1 <;> apply decide_eq_decide.mpr <;> (
      constructor
      · rintro ⟨a, haW, haT⟩
        rcases (hoe_true a).mp haT with rfl | rfl
        · exact Or.inl haW
        · exact Or.inr haW
      · rintro (h | h)
        · exact ⟨_, h, (hoe_true _).mpr (Or.inl rfl)⟩
        · exact ⟨_, h, (hoe_true _).mpr (Or.inr rfl)⟩)
  let inX : Nat → Fin n → Prop := fun w i => ⟨i.val, by have := i.isLt; omega⟩ ∈ wireSet (n + n) C1 w
  let inY : Nat → Fin n → Prop := fun w i => ⟨n + i.val, by have := i.isLt; omega⟩ ∈ wireSet (n + n) C1 w
  have hdiag_disj : ∀ (t : Fin q') (i : Fin n),
      ¬ ((inX (uIn t) i ∨ inY (uIn t) i) ∧ (inX (vIn t) i ∨ inY (vIn t) i)) := by
    intro t i hboth
    have hdiag := heval i i
    simp only [ne_eq, not_true_eq_false, decide_false, Circuit.eval] at hdiag
    have hlen_oe : (oneEach i i).length = n + n := by simp [oneEach]
    rw [handSet_eval _ hlen_oe C.output hout_ge hout_lt] at hdiag
    have ht_true : (C.wires (oneEach i i)).getD (base + (eQ t).1.val) false = true := by
      rw [hand_eval t i i]
      simp [inX, inY, hboth.1, hboth.2]
    have hEx : ∃ t' ∈ andSet C.output, (C.wires (oneEach i i)).getD (base + t'.val) false = true :=
      ⟨(eQ t).1, (eQ t).2, ht_true⟩
    rw [decide_eq_true hEx] at hdiag
    exact Bool.false_ne_true hdiag.symm
  let code : Fin n → Fin q' → Bool := fun i t => decide (inX (vIn t) i ∨ inY (vIn t) i)
  let keep : Bool → Fin n → Finset (Fin q') := fun b i =>
    Finset.univ.filter (fun t : Fin q' =>
      if b then inY (uIn t) i ∨ inY (vIn t) i else inX (uIn t) i ∨ inX (vIn t) i)
  have hsep : ∀ i z : Fin n, i ≠ z →
      ∃ t ∈ keep false i, t ∈ keep true z ∧ code i t ≠ code z t := by
    intro i z hne
    have hoff := heval i z
    simp only [decide_eq_true hne, Circuit.eval] at hoff
    have hlen_oe : (oneEach i z).length = n + n := by simp [oneEach]
    rw [handSet_eval _ hlen_oe C.output hout_ge hout_lt, decide_eq_true_eq] at hoff
    rcases hoff with ⟨t0, ht0Q, ht0_true⟩
    let t : Fin q' := eQ.symm ⟨t0, ht0Q⟩
    have ht_eq : (eQ t).1 = t0 := by simp [t]
    rw [← ht_eq, hand_eval t i z, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht0_true
    rcases ht0_true with ⟨hu1 | hu2, hv1 | hv2⟩
    · exact absurd ⟨Or.inl hu1, Or.inl hv1⟩ (hdiag_disj t i)
    · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv2⟩, ?_⟩
      have hi_f : ¬ (inX (vIn t) i ∨ inY (vIn t) i) := fun h => hdiag_disj t i ⟨Or.inl hu1, h⟩
      have hz_t : inX (vIn t) z ∨ inY (vIn t) z := Or.inr hv2
      simp only [code, decide_eq_false hi_f, decide_eq_true hz_t]
      decide
    · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hv1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu2⟩, ?_⟩
      have hi_t : inX (vIn t) i ∨ inY (vIn t) i := Or.inl hv1
      have hz_f : ¬ (inX (vIn t) z ∨ inY (vIn t) z) := fun h => hdiag_disj t z ⟨Or.inr hu2, h⟩
      simp only [code, decide_eq_true hi_t, decide_eq_false hz_f]
      decide
    · exact absurd ⟨Or.inr hu2, Or.inr hv2⟩ (hdiag_disj t z)
  have hcode_inj : Function.Injective code := by
    intro i z heq
    by_contra hne
    rcases hsep i z hne with ⟨t, _, _, hne_t⟩
    exact hne_t (congrFun heq t)
  have hq'_eq_k : q' = k := by
    have hcard_le : n ≤ 2 ^ q' := by
      calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        _ ≤ Fintype.card (Fin q' → Bool) := Fintype.card_le_of_injective code hcode_inj
        _ = 2 ^ q' := by simp
    by_contra hne
    have hlt : q' ≤ k - 1 := by omega
    have hpow : 2 ^ q' ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) hlt
    omega
  have hkeep_ge3 : ∀ (b : Bool) (i : Fin n), 3 ≤ (keep b i).card := by
    intro b i
    let S : Finset (Fin q' → Bool) :=
      Finset.univ.filter (fun v => ∀ t ∈ keep b i, v t = code i t)
    have hS_card : S.card = 2 ^ (q' - (keep b i).card) := by
      let e : {v : Fin q' → Bool // v ∈ S} ≃ ({t : Fin q' // t ∉ keep b i} → Bool) :=
        { toFun := fun v t => v.1 t.1
          invFun := fun f =>
            ⟨fun t => if h : t ∈ keep b i then code i t else f ⟨t, h⟩, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              intro t ht; simp [ht]⟩
          left_inv := by
            rintro ⟨v, hv⟩; apply Subtype.ext; funext t
            by_cases ht : t ∈ keep b i
            · simp only [ht, ↓reduceDIte]; exact ((Finset.mem_filter.mp hv).2 t ht).symm
            · simp [ht]
          right_inv := by intro f; funext ⟨t, ht⟩; simp [ht] }
      have h1 : S.card = Fintype.card {v : Fin q' → Bool // v ∈ S} := (Fintype.card_coe S).symm
      rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
      have h2 : Fintype.card {t : Fin q' // t ∉ keep b i} = q' - (keep b i).card := by
        have h3 : Fintype.card {t : Fin q' // t ∉ keep b i} = (Finset.univ \ keep b i).card := by
          rw [← Fintype.card_coe]
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨t, ht⟩ => ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩
              invFun := fun ⟨t, ht⟩ => ⟨t, (Finset.mem_sdiff.mp ht).2⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [h3, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      rw [h2]
    have hS_inter : (S ∩ Finset.univ.image code) ⊆ {code i} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvS, hvImg⟩
      rcases Finset.mem_image.mp hvImg with ⟨z, _, rfl⟩
      simp only [Finset.mem_singleton]
      by_contra hne
      have hzne : z ≠ i := fun h => hne (by rw [h])
      cases b with
      | false =>
        rcases hsep i z hzne.symm with ⟨t, ht, _, hct⟩
        exact hct ((Finset.mem_filter.mp hvS).2 t ht).symm
      | true =>
        rcases hsep z i hzne with ⟨t, _, ht, hct⟩
        exact hct ((Finset.mem_filter.mp hvS).2 t ht)
    have hS_le : S.card - 1 ≤ h := by
      have hdisj : (S \ {code i}) ⊆ Finset.univ \ Finset.univ.image code := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvne⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvImg => ?_⟩
        exact hvne (hS_inter (Finset.mem_inter.mpr ⟨hvS, hvImg⟩))
      have hcard_miss : (Finset.univ \ Finset.univ.image code).card = 2 ^ q' - n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_image_of_injective _ hcode_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      have hci_mem : code i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
      have h1 : (S \ {code i}).card = S.card - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hci_mem),
          Finset.card_singleton]
      have h2 := Finset.card_le_card hdisj
      rw [h1, hcard_miss] at h2
      have hpow_q : 2 ^ q' = 2 ^ k := by rw [hq'_eq_k]
      omega
    by_contra hlt3
    have hge : k - 2 ≤ q' - (keep b i).card := by omega
    have hpow : 2 ^ (k - 2) ≤ S.card := by
      rw [hS_card]; exact Nat.pow_le_pow_right (by omega) hge
    have h4mul : 2 ^ k = 4 * 2 ^ (k - 2) := by
      calc 2 ^ k = 2 ^ (2 + (k - 2)) := by rw [Nat.add_sub_cancel' (by omega)]
        _ = 2 ^ 2 * 2 ^ (k - 2) := pow_add 2 2 (k - 2)
        _ = 4 * 2 ^ (k - 2) := by norm_num
    omega
  let outW : Fin (2 * q') → Nat := fun l =>
    let t : Fin q' := ⟨l.val / 2, by have := l.isLt; omega⟩
    if l.val % 2 = 0 then uIn t else vIn t
  have hout_lt' : ∀ l : Fin (2 * q'), outW l < (n + n) + C1.gates.length := by
    intro l
    rw [hC1_len]
    dsimp only [outW]
    split_ifs
    · exact (huv_spec _).1
    · exact (huv_spec _).2.1
  have hlive_in : ∀ idx : Fin (n + n), ∃ l : Fin (2 * q'), idx ∈ wireSet (n + n) C1 (outW l) := by
    intro idx
    by_cases hlow : idx.val < n
    · let i : Fin n := ⟨idx.val, hlow⟩
      have hne : (keep false i).Nonempty := Finset.card_pos.mp (by have := hkeep_ge3 false i; omega)
      rcases hne with ⟨t, ht⟩
      have ht' := (Finset.mem_filter.mp ht).2
      rcases ht' with h1 | h2
      · refine ⟨⟨2 * t.val, by have := t.isLt; omega⟩, ?_⟩
        have hidx_eq : idx = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext rfl
        have hteq : (⟨(2 * t.val) / 2, by have := t.isLt; omega⟩ : Fin q') = t :=
          Fin.ext (by dsimp; omega)
        simp only [outW, show (2 * t.val) % 2 = 0 by omega, ↓reduceIte, hteq]
        rw [hidx_eq]; exact h1
      · refine ⟨⟨2 * t.val + 1, by have := t.isLt; omega⟩, ?_⟩
        have hidx_eq : idx = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext rfl
        have hteq : (⟨(2 * t.val + 1) / 2, by have := t.isLt; omega⟩ : Fin q') = t :=
          Fin.ext (by dsimp; omega)
        simp only [outW, show ¬ ((2 * t.val + 1) % 2 = 0) by omega, ↓reduceIte, hteq]
        rw [hidx_eq]; exact h2
    · let i : Fin n := ⟨idx.val - n, by have := idx.isLt; omega⟩
      have hne : (keep true i).Nonempty := Finset.card_pos.mp (by have := hkeep_ge3 true i; omega)
      rcases hne with ⟨t, ht⟩
      have ht' := (Finset.mem_filter.mp ht).2
      rcases ht' with h1 | h2
      · refine ⟨⟨2 * t.val, by have := t.isLt; omega⟩, ?_⟩
        have hidx_eq : idx = ⟨n + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hteq : (⟨(2 * t.val) / 2, by have := t.isLt; omega⟩ : Fin q') = t :=
          Fin.ext (by dsimp; omega)
        simp only [outW, show (2 * t.val) % 2 = 0 by omega, ↓reduceIte, hteq]
        rw [hidx_eq]; exact h1
      · refine ⟨⟨2 * t.val + 1, by have := t.isLt; omega⟩, ?_⟩
        have hidx_eq : idx = ⟨n + i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hteq : (⟨(2 * t.val + 1) / 2, by have := t.isLt; omega⟩ : Fin q') = t :=
          Fin.ext (by dsimp; omega)
        simp only [outW, show ¬ ((2 * t.val + 1) % 2 = 0) by omega, ↓reduceIte, hteq]
        rw [hidx_eq]; exact h2
  rcases transpose_or_dag (n + n) (2 * q') C1 hC1_rb hC1_or outW hout_lt' hlive_in with
    ⟨DT, inW, hDT_rb, hDT_or, hDT_sz, hinW_lt, hinW_ev⟩
  have hDT_bound : 2 * n + DT.size ≤ 2 * q' + p := by
    have h1 : C1.size = p := hC1_len
    omega
  have hDT_ev : ∀ (b : Bool) (i : Fin n), ∃ w < 2 * q' + DT.size, ∀ l : Fin (2 * q'),
      (DT.wires (List.ofFn (fun h : Fin (2 * q') => decide (h = l)))).getD w false =
        decide (l ∈ targetWord code keep b i) := by
    intro b i
    let idx : Fin (n + n) :=
      if b then ⟨n + i.val, by have := i.isLt; omega⟩ else ⟨i.val, by have := i.isLt; omega⟩
    refine ⟨inW idx, hinW_lt idx, fun l => ?_⟩
    rw [hinW_ev (List.ofFn (fun h : Fin (2 * q') => decide (h = l))) (by simp) idx]
    apply decide_eq_decide.mpr
    have h1 : (∃ x : Fin (2 * q'),
        (List.ofFn (fun h : Fin (2 * q') => decide (h = l))).getD x.val false = true ∧
        idx ∈ wireSet (n + n) C1 (outW x)) ↔ idx ∈ wireSet (n + n) C1 (outW l) := by
      constructor
      · rintro ⟨x, hxT, hxW⟩
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp : x.val < (List.ofFn (fun h : Fin (2 * q') => decide (h = l))).length),
          List.getElem_ofFn, Option.getD_some, Fin.eta, decide_eq_true_eq] at hxT
        exact hxT ▸ hxW
      · intro hlW
        refine ⟨l, ?_, hlW⟩
        simp [List.getD_eq_getElem?_getD]
    rw [h1]
    set t : Fin q' := ⟨l.val / 2, by have := l.isLt; omega⟩
    simp only [targetWord, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmem
      refine ⟨t, ?_, ?_⟩
      · cases b with
        | false =>
          have hidx_eq : idx = ⟨i.val, by have := i.isLt; omega⟩ := rfl
          rw [hidx_eq] at hmem
          dsimp only [outW] at hmem
          by_cases hmod : l.val % 2 = 0
          · simp only [hmod, ↓reduceIte] at hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hmem⟩
          · simp only [hmod, ↓reduceIte] at hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hmem⟩
        | true =>
          have hidx_eq : idx = ⟨n + i.val, by have := i.isLt; omega⟩ := rfl
          rw [hidx_eq] at hmem
          dsimp only [outW] at hmem
          by_cases hmod : l.val % 2 = 0
          · simp only [hmod, ↓reduceIte] at hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hmem⟩
          · simp only [hmod, ↓reduceIte] at hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hmem⟩
      · dsimp only [outW] at hmem
        by_cases hmod : l.val % 2 = 0
        · simp only [hmod, ↓reduceIte] at hmem
          have hcode_f : code i t = false := by
            simp only [code, decide_eq_false_iff_not]
            intro hbad
            cases b with
            | false => exact hdiag_disj t i ⟨Or.inl hmem, hbad⟩
            | true => exact hdiag_disj t i ⟨Or.inr hmem, hbad⟩
          simp only [hcode_f, Bool.false_eq_true, ↓reduceIte, t]
          omega
        · simp only [hmod, ↓reduceIte] at hmem
          have hcode_t : code i t = true := by
            simp only [code, decide_eq_true_eq]
            cases b with
            | false => exact Or.inl hmem
            | true => exact Or.inr hmem
          simp only [hcode_t, ↓reduceIte, t]
          omega
    · rintro ⟨t', ht', hlval⟩
      have ht_eq : t = t' := by
        apply Fin.ext; dsimp only [t]
        cases hc : code i t' <;> simp [hc] at hlval <;> omega
      subst ht_eq
      have ht_mem := (Finset.mem_filter.mp ht').2
      dsimp only [outW]
      cases hc : code i t with
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlval
        have hmod : l.val % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]
        have hnotv : ¬ (inX (vIn t) i ∨ inY (vIn t) i) := by
          simp only [code, decide_eq_false_iff_not] at hc; exact hc
        cases b with
        | false =>
          rcases ht_mem with hu' | hv'
          · exact hu'
          · exact absurd (Or.inl hv') hnotv
        | true =>
          rcases ht_mem with hu' | hv'
          · exact hu'
          · exact absurd (Or.inr hv') hnotv
      | true =>
        simp only [hc, ↓reduceIte] at hlval
        have hmod : ¬ (l.val % 2 = 0) := by omega
        simp only [hmod, ↓reduceIte]
        have hv_yes : inX (vIn t) i ∨ inY (vIn t) i := by
          simp only [code, decide_eq_true_eq] at hc; exact hc
        have hnotu : ¬ (inX (uIn t) i ∨ inY (uIn t) i) := fun hu' => hdiag_disj t i ⟨hu', hv_yes⟩
        cases b with
        | false =>
          rcases ht_mem with hu' | hv'
          · exact absurd (Or.inl hu') hnotu
          · exact hv'
        | true =>
          rcases ht_mem with hu' | hv'
          · exact absurd (Or.inr hu') hnotu
          · exact hv'
  have hchg := crown_charge dpF dpF_zero dpF_one dpF_split q' n DT.size code keep hsep DT
    (le_refl _) hDT_rb hDT_or hDT_ev
  have hterm_ge : ∀ i : Fin n,
      u ≤ (let R := keep false i
           let C := keep true i
           let r := max R.card C.card
           if R ⊆ C ∨ C ⊆ R then 2 ^ (q' - r) * dpF r
           else 2 ^ q' * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0))) := by
    intro i
    have hR3 : 3 ≤ (keep false i).card := hkeep_ge3 false i
    have hC3 : 3 ≤ (keep true i).card := hkeep_ge3 true i
    have hR_le : (keep false i).card ≤ q' := by
      calc (keep false i).card ≤ (Finset.univ : Finset (Fin q')).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = q' := by simp
    have hC_le : (keep true i).card ≤ q' := by
      calc (keep true i).card ≤ (Finset.univ : Finset (Fin q')).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = q' := by simp
    dsimp only
    by_cases hN : keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i
    · simp only [hN, ↓reduceIte]
      rw [hu, ← hq'_eq_k]
      exact dpF_le_pow_mul (by omega) (by omega)
    · have hR2 : 2 ≤ (keep false i).card := by omega
      have hC2 : 2 ≤ (keep true i).card := by omega
      simp only [hN, hR2, hC2, ↓reduceIte]
      rw [hu, hq'_eq_k]
      have := dpF_le_two_mul_pow (by omega : 3 ≤ k)
      omega
  have hsum_ge : n * u ≤ 2 ^ k * DT.size := by
    have h1 : n * u = (Finset.univ : Finset (Fin n)).sum (fun _ => u) := by simp
    rw [h1, ← hq'_eq_k]
    exact le_trans (Finset.sum_le_sum (fun i _ => hterm_ge i)) hchg
  have hDT_ge : u - h ≤ DT.size := by
    have hmul_lt : 2 ^ k * (u - h) < 2 ^ k * (DT.size + 1) := by
      have hident : 2 ^ k * (u - h) = n * u + h * (u - 2 ^ k) := by
        have h1 : 2 ^ k * (u - h) + 2 ^ k * h = 2 ^ k * u := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h2 : n * u + h * (u - 2 ^ k) + 2 ^ k * h = 2 ^ k * u := by
          calc n * u + h * (u - 2 ^ k) + 2 ^ k * h
              = n * u + (h * (u - 2 ^ k) + h * 2 ^ k) := by ring
            _ = n * u + h * ((u - 2 ^ k) + 2 ^ k) := by rw [← Nat.mul_add]
            _ = n * u + h * u := by rw [Nat.sub_add_cancel (by omega)]
            _ = (n + h) * u := by ring
            _ = 2 ^ k * u := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hrhs : 2 ^ k * (DT.size + 1) = 2 ^ k * DT.size + 2 ^ k := by ring
      omega
    have hlt := (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp hmul_lt
    omega
  omega

lemma prune_or_dag (m N : Nat) (D : Circuit) (hrb : ReadsBack m D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (outW : Fin N → Nat) (hout : ∀ x : Fin N, outW x < m + D.gates.length) :
    let keepG := (Finset.Ico m (m + D.gates.length)).filter (fun v => ∃ x : Fin N, v ∈ ancSet m D (outW x))
    ∃ (Dp : Circuit) (outWp : Fin N → Nat),
      Dp.size = keepG.card ∧
      ReadsBack m Dp ∧
      (∀ g ∈ Dp.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ x : Fin N, outWp x < m + Dp.gates.length) ∧
      ∀ x : Fin N, wireSet m Dp (outWp x) = wireSet m D (outW x) := by
  intro keepG
  let isLive : Nat → Prop := fun v => v < m ∨ ∃ x : Fin N, v ∈ ancSet m D (outW x)
  have hbuild : ∀ (t : Nat), t ≤ D.gates.length →
      ∃ (gs : List Gate) (mp : Nat → Nat),
        gs.length = ((Finset.Ico m (m + t)).filter (fun v => ∃ x : Fin N, v ∈ ancSet m D (outW x))).card ∧
        ReadsBack m ⟨gs, 0⟩ ∧
        (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        (∀ v < m + t, isLive v → mp v < m + gs.length ∧ wireSet m ⟨gs, 0⟩ (mp v) = wireSet m D v) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨[], fun v => v, by simp, fun j hj => by simp at hj, by simp, fun v hv _ => ?_⟩
      have hvm : v < m := by omega
      exact ⟨by simpa using hvm, by rw [wireSet_input m ⟨[], 0⟩ hvm, wireSet_input m D hvm]⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨gs, mp, hlen, hrb0, hor0, hspec0⟩
      have hIco : Finset.Ico m (m + (t + 1)) = insert (m + t) (Finset.Ico m (m + t)) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m + t ∉ Finset.Ico m (m + t) := by simp
      by_cases hlive : ∃ x : Fin N, m + t ∈ ancSet m D (outW x)
      · rcases ancSet_gate m D hrb hor (by omega : m ≤ m + t) (by omega) with ⟨ha, hb, hanc⟩
        rcases wireSet_gate m D hrb hor (by omega : m ≤ m + t) (by omega) with ⟨_, _, _, _, hws⟩
        simp only [Nat.add_sub_cancel_left] at ha hb hanc hws
        set a := (gateAt D t).inputs.getD 0 0
        set b := (gateAt D t).inputs.getD 1 0
        have ha_live : isLive a := by
          rcases hlive with ⟨x, hx⟩
          right; refine ⟨x, ancSet_trans m D hrb hor (outW x) (hout x) (m + t) hx ?_⟩
          rw [hanc]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ancSet_self m D _))
        have hb_live : isLive b := by
          rcases hlive with ⟨x, hx⟩
          right; refine ⟨x, ancSet_trans m D hrb hor (outW x) (hout x) (m + t) hx ?_⟩
          rw [hanc]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ancSet_self m D _))
        rcases hspec0 a ha ha_live with ⟨hmpa, hwsa⟩
        rcases hspec0 b hb hb_live with ⟨hmpb, hwsb⟩
        let gNew : Gate := ⟨GateOp.or, [mp a, mp b]⟩
        have hrb1 : ReadsBack m ⟨gs ++ [gNew], 0⟩ := by
          intro j hj v hv
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < gs.length
          · have hgat : gateAt ⟨gs ++ [gNew], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
            rw [hgat] at hv; exact hrb0 j hjlt v hv
          · have hjeq : j = gs.length := by omega
            subst hjeq
            have hgat : gateAt ⟨gs ++ [gNew], 0⟩ gs.length = gNew := by
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hgat] at hv
            simp only [gNew, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> omega
        have hor1 : ∀ g ∈ gs ++ [gNew], g.op = GateOp.or ∧ g.inputs.length = 2 := by
          intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with h1 | rfl
          · exact hor0 g h1
          · exact ⟨rfl, by simp [gNew]⟩
        have hws_old : ∀ u < m + gs.length, wireSet m ⟨gs ++ [gNew], 0⟩ u = wireSet m ⟨gs, 0⟩ u := by
          intro u
          induction u using Nat.strong_induction_on with
          | ind u ihu =>
            intro hu
            by_cases hum : u < m
            · rw [wireSet_input m _ hum, wireSet_input m _ hum]
            · have hge : m ≤ u := by omega
              rcases wireSet_gate m ⟨gs, 0⟩ hrb0 hor0 hge hu with ⟨ha', hb', _, _, hws0⟩
              rcases wireSet_gate m ⟨gs ++ [gNew], 0⟩ hrb1 hor1 hge (by simp; omega) with ⟨_, _, _, _, hws1⟩
              have hgat : gateAt ⟨gs ++ [gNew], 0⟩ (u - m) = gateAt ⟨gs, 0⟩ (u - m) := by
                simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : u - m < gs.length)]
              rw [hws1, hws0, hgat, ihu _ ha' (by omega), ihu _ hb' (by omega)]
        refine ⟨gs ++ [gNew], fun v => if v = m + t then m + gs.length else mp v, ?_, hrb1, hor1, ?_⟩
        · have hflt : (Finset.Ico m (m + (t + 1))).filter (fun v => ∃ x : Fin N, v ∈ ancSet m D (outW x)) =
              insert (m + t) ((Finset.Ico m (m + t)).filter (fun v => ∃ x : Fin N, v ∈ ancSet m D (outW x))) := by
            rw [hIco, Finset.filter_insert, if_pos hlive]
          have hnot_f : m + t ∉ (Finset.Ico m (m + t)).filter (fun v => ∃ x : Fin N, v ∈ ancSet m D (outW x)) :=
            fun h => hnot (Finset.mem_filter.mp h).1
          rw [hflt, Finset.card_insert_of_notMem hnot_f, List.length_append, List.length_singleton, hlen]
        · intro v hv hvL
          by_cases hveq : v = m + t
          · subst hveq
            simp only [↓reduceIte]
            refine ⟨by simp, ?_⟩
            rcases wireSet_gate m ⟨gs ++ [gNew], 0⟩ hrb1 hor1 (Nat.le_add_right m gs.length)
              (by simp) with ⟨_, _, _, _, hws_new⟩
            have hgat : gateAt ⟨gs ++ [gNew], 0⟩ (m + gs.length - m) = gNew := by
              simp only [Nat.add_sub_cancel_left, gateAt, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                Option.getD_some]
            rw [hws_new, hgat]
            simp only [gNew, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some]
            rw [hws_old (mp a) hmpa, hws_old (mp b) hmpb, hwsa, hwsb, hws]
          · simp only [hveq, ↓reduceIte]
            rcases hspec0 v (by omega) hvL with ⟨hmpv, hwsv⟩
            exact ⟨by simp; omega, (hws_old (mp v) hmpv).trans hwsv⟩
      · refine ⟨gs, mp, ?_, hrb0, hor0, ?_⟩
        · have hflt : (Finset.Ico m (m + (t + 1))).filter (fun v => ∃ x : Fin N, v ∈ ancSet m D (outW x)) =
              (Finset.Ico m (m + t)).filter (fun v => ∃ x : Fin N, v ∈ ancSet m D (outW x)) := by
            rw [hIco, Finset.filter_insert, if_neg hlive]
          rw [hflt]; exact hlen
        · intro v hv hvL
          have hne : v ≠ m + t := by
            intro heq; subst heq
            rcases hvL with hlt | hex
            · omega
            · exact hlive hex
          exact hspec0 v (by omega) hvL
  rcases hbuild D.gates.length (le_refl _) with ⟨gs, mp, hlen, hrb', hor', hspec'⟩
  refine ⟨⟨gs, 0⟩, fun x => mp (outW x), hlen, hrb', hor', ?_, ?_⟩
  · intro x
    have hL : isLive (outW x) := Or.inr ⟨x, ancSet_self m D (outW x)⟩
    exact (hspec' (outW x) (hout x) hL).1
  · intro x
    have hL : isLive (outW x) := Or.inr ⟨x, ancSet_self m D (outW x)⟩
    exact (hspec' (outW x) (hout x) hL).2

lemma layer_upper {k h u s : Nat} (hk : 4 ≤ k) (hdec : decPred k u) (hu : u = dpF k)
    (hh : h * (u - 2 ^ k) < 2 ^ k) (hs : 2 * (2 ^ k - h) + u ≤ s + h + 1) :
    layerPred (2 ^ k - h) k s := by
  have hu_ge : 2 ^ k + 8 ≤ u := by rw [hu]; exact dpF_ge_pow_add_eight k hk
  have h8h : 8 * h < 2 ^ k := by
    have h1 : h * 8 ≤ h * (u - 2 ^ k) := Nat.mul_le_mul_left h (by omega)
    omega
  set n := 2 ^ k - h
  have hn_gt_half : 2 ^ (k - 1) < n := by
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  rcases normalize_dec (by omega : 0 < k) hdec with ⟨D0, hD0_sz, hD0_rb, hD0_or, hD0_ev⟩
  let w0 : Fin (2 ^ k) → Nat := fun x => Classical.choose (hD0_ev x)
  have hw0_lt : ∀ x : Fin (2 ^ k), w0 x < 2 * k + D0.gates.length :=
    fun x => (Classical.choose_spec (hD0_ev x)).1
  have hw0_ws : ∀ (x : Fin (2 ^ k)) (l : Fin (2 * k)),
      l ∈ wireSet (2 * k) D0 (w0 x) ↔ (x.val.testBit (l.val / 2) == decide (l.val % 2 = 1)) = true := by
    intro x l
    have h1 := (Classical.choose_spec (hD0_ev x)).2 l
    have h2 := eval_wireSet (2 * k) D0 hD0_rb hD0_or (w0 x) (hw0_lt x) l
    have h3 : decide (l ∈ wireSet (2 * k) D0 (w0 x)) =
        (x.val.testBit (l.val / 2) == decide (l.val % 2 = 1)) := h2.symm.trans h1
    rw [← h3, decide_eq_true_eq]
  let out0 : Fin n → Nat := fun x => w0 ⟨x.val, by have := x.isLt; omega⟩
  have hout0_lt : ∀ x : Fin n, out0 x < 2 * k + D0.gates.length := fun x => hw0_lt _
  rcases prune_or_dag (2 * k) n D0 hD0_rb hD0_or out0 hout0_lt with
    ⟨Dp, outp, hDp_sz, hDp_rb, hDp_or, houtp_lt, hDp_ws⟩
  have hDp_le : Dp.size ≤ u - h := by
    let delSet : Finset (Fin (2 ^ k)) := Finset.univ.filter (fun y => n ≤ y.val)
    have hdel_card : delSet.card = h := by
      let e : {y : Fin (2 ^ k) // y ∈ delSet} ≃ Fin h :=
        { toFun := fun ⟨y, hy⟩ => ⟨y.val - n, by have := y.isLt; have := (Finset.mem_filter.mp hy).2; omega⟩
          invFun := fun j => ⟨⟨n + j.val, by have := j.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
          left_inv := by rintro ⟨y, hy⟩; apply Subtype.ext; apply Fin.ext; have := (Finset.mem_filter.mp hy).2; dsimp; omega
          right_inv := by intro j; apply Fin.ext; dsimp; omega }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
    have hw0_inj : Function.Injective w0 := by
      intro x1 x2 heq
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < k
      · let l : Fin (2 * k) := ⟨2 * j + 1, by omega⟩
        have h1 := hw0_ws x1 l
        have h2 := hw0_ws x2 l
        rw [heq] at h1
        have hiff := h1.symm.trans h2
        have hd : l.val / 2 = j := by dsimp [l]; omega
        have hm : l.val % 2 = 1 := by dsimp [l]; omega
        simp only [hd, hm, decide_true, beq_true] at hiff
        exact Bool.eq_iff_iff.mpr hiff
      · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x1.isLt hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le x2.isLt hpow)]
    have hw0_gate : ∀ y : Fin (2 ^ k), 2 * k ≤ w0 y := by
      intro y
      by_contra hlt
      have hlt' : w0 y < 2 * k := by omega
      have hws := wireSet_input (2 * k) D0 hlt'
      let l0 : Fin (2 * k) := ⟨if y.val.testBit 0 then 1 else 0, by split_ifs <;> omega⟩
      let l1 : Fin (2 * k) := ⟨2 + if y.val.testBit 1 then 1 else 0, by split_ifs <;> omega⟩
      have hm0 : l0 ∈ wireSet (2 * k) D0 (w0 y) := by
        rw [hw0_ws]; dsimp only [l0]
        rcases Bool.eq_false_or_eq_true (y.val.testBit 0) with hy0 | hy0 <;> simp [hy0]
      have hm1 : l1 ∈ wireSet (2 * k) D0 (w0 y) := by
        rw [hw0_ws]; dsimp only [l1]
        rcases Bool.eq_false_or_eq_true (y.val.testBit 1) with hy1 | hy1 <;> simp [hy1]
      rw [hws, Finset.mem_singleton] at hm0 hm1
      have hne : l0 ≠ l1 := by
        intro h; have := congrArg Fin.val h; dsimp only [l0, l1] at this
        split_ifs at this <;> omega
      exact hne (hm0.trans hm1.symm)
    let delW := delSet.image w0
    have hdelW_sub : delW ⊆ Finset.Ico (2 * k) (2 * k + D0.gates.length) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
      exact Finset.mem_Ico.mpr ⟨hw0_gate y, hw0_lt y⟩
    have hdelW_card : delW.card = h := by
      rw [Finset.card_image_of_injective _ hw0_inj, hdel_card]
    let keepG := (Finset.Ico (2 * k) (2 * k + D0.gates.length)).filter
      (fun v => ∃ x : Fin n, v ∈ ancSet (2 * k) D0 (out0 x))
    have hdisj_del : Disjoint keepG delW := by
      rw [Finset.disjoint_left]
      intro v hvK hvD
      rcases (Finset.mem_filter.mp hvK).2 with ⟨x, hxAnc⟩
      rcases Finset.mem_image.mp hvD with ⟨y, hyD, rfl⟩
      have hsub_ws : wireSet (2 * k) D0 (w0 y) ⊆ wireSet (2 * k) D0 (out0 x) := by
        intro l hl
        have hanc_l : l.val ∈ ancSet (2 * k) D0 (w0 y) :=
          (mem_ancSet_iff_mem_wireSet (2 * k) D0 hD0_rb hD0_or (w0 y) (hw0_lt y) l).mpr hl
        exact (mem_ancSet_iff_mem_wireSet (2 * k) D0 hD0_rb hD0_or (out0 x) (hout0_lt x) l).mp
          (ancSet_trans (2 * k) D0 hD0_rb hD0_or (out0 x) (hout0_lt x) (w0 y) hxAnc hanc_l)
      have hne_yx : y.val ≠ x.val := by
        have := (Finset.mem_filter.mp hyD).2; have := x.isLt; omega
      have hdiff_bit : ∃ j < k, y.val.testBit j ≠ x.val.testBit j := by
        by_contra hall
        push Not at hall
        apply hne_yx
        apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < k
        · exact hall j hj
        · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt hpow),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by have := x.isLt; omega : x.val < 2 ^ k) hpow)]
      rcases hdiff_bit with ⟨j, hj, hjb⟩
      let l : Fin (2 * k) := ⟨2 * j + if y.val.testBit j then 1 else 0, by
        cases y.val.testBit j <;> dsimp <;> omega⟩
      have hly : l ∈ wireSet (2 * k) D0 (w0 y) := by
        rw [hw0_ws]; dsimp only [l]
        rcases Bool.eq_false_or_eq_true (y.val.testBit j) with hyj | hyj <;>
          simp [hyj, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
      have hlx := hsub_ws hly
      rw [hw0_ws] at hlx
      dsimp only [l, out0] at hlx
      rcases Bool.eq_false_or_eq_true (y.val.testBit j) with hyj | hyj <;>
        rcases Bool.eq_false_or_eq_true (x.val.testBit j) with hxj | hxj <;>
        simp [hyj, hxj, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at hlx hjb
    have hkeep_le : keepG.card + delW.card ≤ (Finset.Ico (2 * k) (2 * k + D0.gates.length)).card := by
      rw [← Finset.card_union_of_disjoint hdisj_del]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hdelW_sub)
    have hico_c : (Finset.Ico (2 * k) (2 * k + D0.gates.length)).card = D0.size := by
      simp [Circuit.size, Nat.card_Ico]
    change Dp.size = keepG.card at hDp_sz
    omega
  have hlive_Dp : ∀ l : Fin (2 * k), ∃ x : Fin n, l ∈ wireSet (2 * k) Dp (outp x) := by
    intro l
    let j := l.val / 2
    have hj : j < k := by have := l.isLt; omega
    let bit := decide (l.val % 2 = 1)
    let xVal := if bit then 2 ^ j else 0
    have hx_lt : xVal < n := by
      dsimp only [xVal]
      split_ifs
      · have hpow : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · omega
    refine ⟨⟨xVal, hx_lt⟩, ?_⟩
    rw [hDp_ws, hw0_ws]
    dsimp only [xVal, j, bit]
    by_cases hmod : l.val % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte, beq_true]
      exact Nat.testBit_two_pow_self
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, beq_false]
      simp
  rcases transpose_or_dag (2 * k) n Dp hDp_rb hDp_or outp houtp_lt hlive_Dp with
    ⟨DT, inW, hDT_rb, hDT_or, hDT_sz, hinW_lt, hinW_ev⟩
  have hDT_le : 2 * k + DT.size ≤ n + (u - h) := le_trans hDT_sz (Nat.add_le_add_left hDp_le n)
  let gs1a : List Gate := (List.finRange n).map (fun i => ⟨GateOp.or, [i.val, n + i.val]⟩)
  let gs1b : List Gate := DT.gates.map (fun g => ⟨GateOp.or, g.inputs.map (fun w => n + n + w)⟩)
  let p := n + DT.size
  let wireL : Fin k → Nat := fun t => n + n + inW ⟨2 * t.val, by have := t.isLt; omega⟩
  let wireR : Fin k → Nat := fun t => n + n + inW ⟨2 * t.val + 1, by have := t.isLt; omega⟩
  let gs2 : List Gate := (List.finRange k).map (fun t => ⟨GateOp.and, [wireL t, wireR t]⟩)
  let topBase := n + n + p
  let gs3 : List Gate :=
    (List.range (k - 1)).map (fun r =>
      if r = 0 then ⟨GateOp.or, [topBase, topBase + 1]⟩
      else ⟨GateOp.or, [topBase + k + (r - 1), topBase + (r + 1)]⟩)
  let C : Circuit := ⟨gs1a ++ gs1b ++ gs2 ++ gs3, topBase + k + (k - 2)⟩
  have h1a_len : gs1a.length = n := by simp [gs1a]
  have h1b_len : gs1b.length = DT.size := by simp [gs1b, Circuit.size]
  have h2_len : gs2.length = k := by simp [gs2]
  have h3_len : gs3.length = k - 1 := by simp [gs3]
  have hC_len : C.size = p + k + (k - 1) := by
    simp only [C, Circuit.size, List.length_append, h1a_len, h1b_len, h2_len, h3_len, p]
  have hC_le : C.size ≤ s := by omega
  have hC_rb : ReadsBack (n + n) C := by
    intro j hj v hv
    have hj' : j < n + DT.size + k + (k - 1) := by
      simp only [C, List.length_append, h1a_len, h1b_len, h2_len, h3_len] at hj; exact hj
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, C] at hv
    by_cases h1 : j < n
    · rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; omega),
        List.getElem_append_left (by simp [h1a_len, h1b_len]; omega),
        List.getElem_append_left (by simp [h1a_len]; omega)] at hv
      simp only [gs1a, List.getElem_map, List.getElem_finRange, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl <;> omega
    · by_cases h2 : j < p
      · rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; omega),
          List.getElem_append_left (by simp [h1a_len, h1b_len]; omega),
          List.getElem_append_right (by simp [h1a_len]; omega)] at hv
        simp only [gs1b, List.getElem_map, List.mem_map] at hv
        rcases hv with ⟨w, hw, rfl⟩
        have hidx_dt : j - gs1a.length < DT.gates.length := by
          rw [h1a_len]; dsimp only [p] at h2; simp [Circuit.size] at h2; omega
        have hrb_w := hDT_rb (j - gs1a.length) hidx_dt
          w (by
            have hgat : gateAt DT (j - gs1a.length) = DT.gates[j - gs1a.length]'hidx_dt := by
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_dt, Option.getD_some]
            rw [hgat]; exact hw)
        rw [h1a_len] at hrb_w; omega
      · by_cases h3 : j < p + k
        · rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; omega),
            List.getElem_append_right (by simp [h1a_len, h1b_len]; omega)] at hv
          simp only [gs2, List.getElem_map, List.getElem_finRange, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl
          · simp only [wireL, Fin.val_cast]
            have := hinW_lt ⟨2 * (j - (gs1a ++ gs1b).length), by simp [h1a_len, h1b_len]; omega⟩
            dsimp only [p] at h2; omega
          · simp only [wireR, Fin.val_cast]
            have := hinW_lt ⟨2 * (j - (gs1a ++ gs1b).length) + 1, by simp [h1a_len, h1b_len]; omega⟩
            dsimp only [p] at h2; omega
        · rw [List.getElem_append_right (by simp [h1a_len, h1b_len, h2_len]; omega)] at hv
          simp only [gs3, List.getElem_map, List.getElem_range] at hv
          split_ifs at hv with hz
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> (dsimp only [topBase]; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> (simp only [List.length_append, h1a_len, h1b_len, h2_len] at hz ⊢; dsimp only [topBase, p] at *; omega)
  have hC_gates : ∀ j < C.size,
      let g := gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = GateOp.or
       else if j < p + k then g.op = GateOp.and ∧ ∀ w ∈ g.inputs, w < n + n + p
       else g.op = GateOp.or ∧ ∀ w ∈ g.inputs, n + n + p ≤ w) := by
    intro j hj
    have hj_len : j < C.gates.length := hj
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len, Option.getD_some, C]
    by_cases h1 : j < n
    · have hjp : j < p := by dsimp only [p]; omega
      rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; omega),
        List.getElem_append_left (by simp [h1a_len, h1b_len]; omega),
        List.getElem_append_left (by simp [h1a_len]; omega)]
      simp [gs1a, hjp]
    · by_cases h2 : j < p
      · rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; omega),
          List.getElem_append_left (by simp [h1a_len, h1b_len]; omega),
          List.getElem_append_right (by simp [h1a_len]; omega)]
        simp only [gs1b, List.getElem_map, h2, ↓reduceIte, List.length_map, and_true]
        exact (hDT_or _ (List.getElem_mem _)).2
      · by_cases h3 : j < p + k
        · rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; omega),
            List.getElem_append_right (by simp [h1a_len, h1b_len]; omega)]
          simp only [gs2, List.getElem_map, List.getElem_finRange, h2, h3, ↓reduceIte,
            List.length_cons, List.length_nil, true_and]
          intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp only [wireL, Fin.val_cast]
            have := hinW_lt ⟨2 * (j - (gs1a ++ gs1b).length), by simp [h1a_len, h1b_len]; omega⟩
            dsimp only [p]; omega
          · simp only [wireR, Fin.val_cast]
            have := hinW_lt ⟨2 * (j - (gs1a ++ gs1b).length) + 1, by simp [h1a_len, h1b_len]; omega⟩
            dsimp only [p]; omega
        · rw [List.getElem_append_right (by simp [h1a_len, h1b_len, h2_len]; omega)]
          simp only [gs3, List.getElem_map, List.getElem_range, h2, h3, ↓reduceIte]
          split_ifs
          · refine ⟨by simp, rfl, fun w hw => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> (dsimp only [topBase]; omega)
          · refine ⟨by simp, rfl, fun w hw => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> (dsimp only [topBase]; omega)
  refine ⟨C, p, k, hC_le, by omega, le_refl k, by omega, by dsimp only [C, topBase]; omega,
    by dsimp only [C, topBase]; rw [hC_len]; omega, hC_rb, hC_gates, ?_⟩
  intro i j
  let inp := oneEach i j
  have hinp_len : inp.length = n + n := by simp [inp, oneEach]
  have hz_eval : ∀ m : Fin n, (C.wires inp).getD (n + n + m.val) false = decide (m = i ∨ m = j) := by
    intro m
    have hm_lt : m.val < C.gates.length := by rw [← Circuit.size, hC_len]; dsimp only [p]; omega
    have hread : ∀ w ∈ (gateAt C m.val).inputs, w < inp.length + m.val := by
      intro w hw; have := hC_rb m.val hm_lt w hw; omega
    have hgat : gateAt C m.val = ⟨GateOp.or, [m.val, n + m.val]⟩ := by
      simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some, C]
      rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; have := m.isLt; omega),
        List.getElem_append_left (by simp [h1a_len, h1b_len]; have := m.isLt; omega),
        List.getElem_append_left (by simp [h1a_len])]
      simp [gs1a]
    rw [← hinp_len, wires_getD_gate C inp m.val hm_lt hread, hgat]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
      Bool.or_false]
    rw [wires_getD_input C inp m.val (by have := m.isLt; omega),
      wires_getD_input C inp (n + m.val) (by have := m.isLt; omega)]
    have h1 : inp.getD m.val false = decide (m = i) := by
      simp only [inp, oneEach, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; have := m.isLt; omega : m.val < (List.ofFn (fun x : Fin n => decide (x = i)) ++ List.ofFn (fun y : Fin n => decide (y = j))).length),
        Option.getD_some]
      rw [List.getElem_append_left (by simp)]
      simp
    have h2 : inp.getD (n + m.val) false = decide (m = j) := by
      simp only [inp, oneEach, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp : n + m.val < (List.ofFn (fun x : Fin n => decide (x = i)) ++ List.ofFn (fun y : Fin n => decide (y = j))).length),
        Option.getD_some]
      rw [List.getElem_append_right (by simp)]
      simp [Fin.ext_iff]
    rw [h1, h2, Bool.eq_iff_iff]
    simp
  let zVec : List Bool := List.ofFn (fun m : Fin n => decide (m = i ∨ m = j))
  have hzVec_len : zVec.length = n := by simp [zVec]
  have hDT_shift : ∀ u < n + DT.gates.length,
      (C.wires inp).getD (n + n + u) false = (DT.wires zVec).getD u false := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      by_cases hun : u < n
      · rw [wires_getD_input DT zVec u (by omega)]
        have h1 := hz_eval ⟨u, hun⟩
        rw [h1]
        simp [zVec, List.getD_eq_getElem?_getD, hun]
      · set r := u - n
        have hr : r < DT.gates.length := by omega
        have hjC : n + r < C.gates.length := by rw [← Circuit.size, hC_len]; dsimp only [p]; simp [Circuit.size]; omega
        have hgat_DT : gateAt DT r = DT.gates[r]'hr := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        rcases hDT_or (DT.gates[r]'hr) (List.getElem_mem hr) with ⟨hop, hlen2⟩
        rcases List.length_eq_two.mp hlen2 with ⟨a0, b0, hlist⟩
        have ha_lt : a0 < u := by
          have := hDT_rb r hr a0 (by rw [hgat_DT, hlist]; simp); omega
        have hb_lt : b0 < u := by
          have := hDT_rb r hr b0 (by rw [hgat_DT, hlist]; simp); omega
        have hgat_C : gateAt C (n + r) = ⟨GateOp.or, [n + n + a0, n + n + b0]⟩ := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC, Option.getD_some, C]
          rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len]; simp [Circuit.size]; omega),
            List.getElem_append_left (by simp [h1a_len, h1b_len]; simp [Circuit.size]; omega),
            List.getElem_append_right (by simp [h1a_len])]
          simp only [gs1b, h1a_len, Nat.add_sub_cancel_left, List.getElem_map, hlist, List.map_cons,
            List.map_nil]
        have hread_C : ∀ w ∈ (gateAt C (n + r)).inputs, w < inp.length + (n + r) := by
          intro w hw; have := hC_rb (n + r) hjC w hw; omega
        have hread_DT : ∀ w ∈ (gateAt DT r).inputs, w < zVec.length + r := by
          intro w hw; have := hDT_rb r hr w hw; omega
        have hpos_C : n + n + u = inp.length + (n + r) := by omega
        have hpos_DT : u = zVec.length + r := by omega
        rw [hpos_C, wires_getD_gate C inp (n + r) hjC hread_C, hgat_C,
          hpos_DT, wires_getD_gate DT zVec r hr hread_DT, hgat_DT, hop, hlist]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
          Bool.or_false]
        rw [ih a0 ha_lt (by omega), ih b0 hb_lt (by omega)]
  have hAnd_eval : ∀ t : Fin k,
      (C.wires inp).getD (topBase + t.val) false = decide (i.val.testBit t.val ≠ j.val.testBit t.val) := by
    intro t
    have hjC : p + t.val < C.gates.length := by rw [← Circuit.size, hC_len]; have := t.isLt; omega
    have hread : ∀ w ∈ (gateAt C (p + t.val)).inputs, w < inp.length + (p + t.val) := by
      intro w hw; have := hC_rb (p + t.val) hjC w hw; omega
    have hgat : gateAt C (p + t.val) = ⟨GateOp.and, [wireL t, wireR t]⟩ := by
      simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC, Option.getD_some, C]
      rw [List.getElem_append_left (by simp [h1a_len, h1b_len, h2_len, p]; have := t.isLt; omega),
        List.getElem_append_right (by simp [h1a_len, h1b_len, p])]
      simp only [gs2, List.length_append, h1a_len, h1b_len, p, Nat.add_sub_cancel_left,
        List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
    have hpos : topBase + t.val = inp.length + (p + t.val) := by dsimp only [topBase]; omega
    rw [hpos, wires_getD_gate C inp (p + t.val) hjC hread, hgat]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
      Bool.and_true]
    have hL : (C.wires inp).getD (wireL t) false = decide (i.val.testBit t.val = false ∨ j.val.testBit t.val = false) := by
      dsimp only [wireL]
      rw [hDT_shift _ (hinW_lt _), hinW_ev zVec hzVec_len _]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨x, hxZ, hxW⟩
        rw [hDp_ws, hw0_ws] at hxW
        have hdiv : (2 * t.val) / 2 = t.val := by omega
        have hmod : (2 * t.val) % 2 = 0 := by omega
        simp only [hdiv, hmod, show ¬ (0 = 1) by omega, decide_false, beq_false, Bool.not_eq_true'] at hxW
        simp only [zVec, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp : x.val < (List.ofFn (fun m : Fin n => decide (m = i ∨ m = j))).length),
          List.getElem_ofFn, Option.getD_some, Fin.eta, decide_eq_true_eq] at hxZ
        rcases hxZ with rfl | rfl
        · exact Or.inl hxW
        · exact Or.inr hxW
      · rintro (hi0 | hj0)
        · refine ⟨i, by simp [zVec, List.getD_eq_getElem?_getD], ?_⟩
          rw [hDp_ws, hw0_ws]; simp [show (2 * t.val) / 2 = t.val by omega, show (2 * t.val) % 2 = 0 by omega, hi0]
        · refine ⟨j, by simp [zVec, List.getD_eq_getElem?_getD], ?_⟩
          rw [hDp_ws, hw0_ws]; simp [show (2 * t.val) / 2 = t.val by omega, show (2 * t.val) % 2 = 0 by omega, hj0]
    have hR : (C.wires inp).getD (wireR t) false = decide (i.val.testBit t.val = true ∨ j.val.testBit t.val = true) := by
      dsimp only [wireR]
      rw [hDT_shift _ (hinW_lt _), hinW_ev zVec hzVec_len _]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨x, hxZ, hxW⟩
        rw [hDp_ws, hw0_ws] at hxW
        have hdiv : (2 * t.val + 1) / 2 = t.val := by omega
        have hmod : (2 * t.val + 1) % 2 = 1 := by omega
        simp only [hdiv, hmod, decide_true, beq_true] at hxW
        simp only [zVec, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp : x.val < (List.ofFn (fun m : Fin n => decide (m = i ∨ m = j))).length),
          List.getElem_ofFn, Option.getD_some, Fin.eta, decide_eq_true_eq] at hxZ
        rcases hxZ with rfl | rfl
        · exact Or.inl hxW
        · exact Or.inr hxW
      · rintro (hi1 | hj1)
        · refine ⟨i, by simp [zVec, List.getD_eq_getElem?_getD], ?_⟩
          rw [hDp_ws, hw0_ws]; simp [show (2 * t.val + 1) / 2 = t.val by omega, show (2 * t.val + 1) % 2 = 1 by omega, hi1]
        · refine ⟨j, by simp [zVec, List.getD_eq_getElem?_getD], ?_⟩
          rw [hDp_ws, hw0_ws]; simp [show (2 * t.val + 1) / 2 = t.val by omega, show (2 * t.val + 1) % 2 = 1 by omega, hj1]
    rw [hL, hR]
    cases i.val.testBit t.val <;> cases j.val.testBit t.val <;> decide
  have hTop_eval : ∀ r < k - 1,
      (C.wires inp).getD (topBase + k + r) false =
        decide (∃ t : Fin k, t.val ≤ r + 1 ∧ i.val.testBit t.val ≠ j.val.testBit t.val) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hjC : p + k + 0 < C.gates.length := by rw [← Circuit.size, hC_len]; omega
      have hread : ∀ w ∈ (gateAt C (p + k + 0)).inputs, w < inp.length + (p + k + 0) := by
        intro w hw; have := hC_rb (p + k + 0) hjC w hw; omega
      have hgat : gateAt C (p + k + 0) = ⟨GateOp.or, [topBase, topBase + 1]⟩ := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC, Option.getD_some, C]
        rw [List.getElem_append_right (by simp [h1a_len, h1b_len, h2_len, p]; omega)]
        simp only [gs3, List.getElem_map, List.getElem_range]
        rw [show p + k + 0 - (gs1a ++ gs1b ++ gs2).length = 0 by simp [h1a_len, h1b_len, h2_len, p]; omega]
        simp
      have hpos : topBase + k + 0 = inp.length + (p + k + 0) := by dsimp only [topBase]; omega
      rw [hpos, wires_getD_gate C inp (p + k + 0) hjC hread, hgat]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      have h0 := hAnd_eval ⟨0, by omega⟩
      have h1 := hAnd_eval ⟨1, by omega⟩
      simp only [Nat.add_zero] at h0
      rw [h0, h1, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact ⟨⟨0, by omega⟩, by dsimp; omega, h⟩
        · exact ⟨⟨1, by omega⟩, by dsimp; omega, h⟩
      · rintro ⟨t, htle, hne⟩
        have ht01 : t.val = 0 ∨ t.val = 1 := by omega
        rcases ht01 with ht0 | ht1
        · left; rw [← ht0]; exact hne
        · right; rw [← ht1]; exact hne
    | succ r ih =>
      intro hr
      have hjC : p + k + (r + 1) < C.gates.length := by rw [← Circuit.size, hC_len]; omega
      have hread : ∀ w ∈ (gateAt C (p + k + (r + 1))).inputs, w < inp.length + (p + k + (r + 1)) := by
        intro w hw; have := hC_rb (p + k + (r + 1)) hjC w hw; omega
      have hgat : gateAt C (p + k + (r + 1)) = ⟨GateOp.or, [topBase + k + r, topBase + (r + 2)]⟩ := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC, Option.getD_some, C]
        rw [List.getElem_append_right (by simp [h1a_len, h1b_len, h2_len, p]; omega)]
        simp only [gs3, List.getElem_map, List.getElem_range]
        rw [show p + k + (r + 1) - (gs1a ++ gs1b ++ gs2).length = r + 1 by simp [h1a_len, h1b_len, h2_len, p]; omega]
        simp
      have hpos : topBase + k + (r + 1) = inp.length + (p + k + (r + 1)) := by dsimp only [topBase]; omega
      rw [hpos, wires_getD_gate C inp (p + k + (r + 1)) hjC hread, hgat]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      rw [ih (by omega), hAnd_eval ⟨r + 2, by omega⟩, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨t, htle, hne⟩ | hne)
        · exact ⟨t, by omega, hne⟩
        · exact ⟨⟨r + 2, by omega⟩, by dsimp; omega, hne⟩
      · rintro ⟨t, htle, hne⟩
        by_cases ht2 : t.val = r + 2
        · right; rw [← ht2]; exact hne
        · left; exact ⟨t, by omega, hne⟩
  simp only [Circuit.eval, C]
  have hf := hTop_eval (k - 2) (by omega)
  change (C.wires inp).getD (topBase + k + (k - 2)) false = _
  rw [hf]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨t, _, hne⟩ hij
    subst hij; exact hne rfl
  · intro hne
    by_contra hall
    push Not at hall
    apply hne; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < k
    · exact hall ⟨t, ht⟩ (by omega)
    · have hpow : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by have := i.isLt; omega : i.val < 2 ^ k) hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by have := j.isLt; omega : j.val < 2 ^ k) hpow)]

end

end PEqualNP.Outside.L_lib_1721_aux

theorem PEqualNP.Outside.L_lib_1721 :
let dec := fun (r budget : ℕ) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : ℕ, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))
let layer := fun (n k s : Nat) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat),
    C.size ≤ s ∧ 0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
    n+n+p ≤ C.output ∧ C.output < n+n+C.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+n) C ∧
    (∀ j < C.size,
      let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = PEqualNP.CircuitLowerBounds.GateOp.or
       else if j < p+q then g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧
         ∀ w ∈ g.inputs, w < n+n+p
       else g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
         ∀ w ∈ g.inputs, n+n+p ≤ w)) ∧
    ∀ i j : Fin n, C.eval (PEqualNP.Represents.oneEach i j) = decide (i ≠ j)
∀ k h u s : Nat, 4 ≤ k → dec k u → (∀ v, dec k v → u ≤ v) →
  h*(u-2^k) < 2^k →
  (layer (2^k-h) k s ↔ 2*(2^k-h)+u ≤ s+h+1) := by
  intro dec layer k h u s hk hdec hmin hh
  have hu : u = PEqualNP.Outside.L_lib_1721_aux.dpF k :=
    PEqualNP.Outside.L_lib_1721_aux.eq_dpF_of_opt (by omega) hdec hmin
  constructor
  · exact PEqualNP.Outside.L_lib_1721_aux.layer_lower hk hu hh
  · exact PEqualNP.Outside.L_lib_1721_aux.layer_upper hk hdec hu hh
