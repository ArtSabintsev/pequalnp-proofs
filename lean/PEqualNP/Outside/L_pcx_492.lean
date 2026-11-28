import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_492_aux

def wrongColor (b : Bool) : Fin 3 :=
  if b then 0 else 1

def goodColor (b : Bool) : Fin 3 :=
  if b then 1 else 0

def pickAvoid (x y : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 then 0
  else if x ≠ 1 ∧ y ≠ 1 then 1
  else 2

lemma pickAvoid_ne_left : ∀ x y : Fin 3, pickAvoid x y ≠ x := by
  decide

lemma pickAvoid_ne_right : ∀ x y : Fin 3, pickAvoid x y ≠ y := by
  decide

lemma fin3_eq_of_ne_ne : ∀ x y z w : Fin 3, x ≠ y → z ≠ x → z ≠ y → w ≠ x → w ≠ y → z = w := by
  decide

lemma fin3_ne_of_two : ∀ x y z : Fin 3, x ≠ y → x ≠ z ∨ y ≠ z := by
  decide

lemma fin3_two_of_ne_colors : ∀ (b : Bool) (c : Fin 3), c ≠ wrongColor b → c ≠ goodColor b → c = 2 := by
  decide

lemma fin3_eq_wrong_or_good : ∀ (b : Bool) (c : Fin 3), c ≠ 2 → c = wrongColor b ∨ c = goodColor b := by
  decide

lemma wrongColor_ne_goodColor : ∀ b : Bool, wrongColor b ≠ goodColor b := by
  decide

lemma wrongColor_ne_two : ∀ b : Bool, wrongColor b ≠ 2 := by
  decide

lemma goodColor_ne_two : ∀ b : Bool, goodColor b ≠ 2 := by
  decide

def decode (d : Nat) (c : Fin (3 ^ d)) (r : Fin d) : Fin 3 :=
  ⟨(c.val / 3 ^ r.val) % 3, Nat.mod_lt _ (by omega)⟩

def encode : (d : Nat) → (Fin d → Fin 3) → Fin (3 ^ d)
  | 0, _ => ⟨0, by simp⟩
  | d + 1, w =>
    ⟨(w 0).val + 3 * (encode d (fun r => w r.succ)).val, by
      have h1 : (w 0).val < 3 := (w 0).isLt
      have h2 : (encode d (fun r => w r.succ)).val < 3 ^ d := (encode d (fun r => w r.succ)).isLt
      rw [Nat.pow_succ]
      omega⟩

lemma decode_encode (d : Nat) (w : Fin d → Fin 3) (r : Fin d) :
    decode d (encode d w) r = w r := by
  induction d with
  | zero => exact r.elim0
  | succ d ih =>
    refine Fin.cases ?_ ?_ r
    · apply Fin.ext
      dsimp [decode, encode]
      have h1 : (w 0).val < 3 := (w 0).isLt
      omega
    · intro r'
      have hdiv : ((w 0).val + 3 * (encode d (fun s => w s.succ)).val) / 3 ^ (r'.val + 1) =
          (encode d (fun s => w s.succ)).val / 3 ^ r'.val := by
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have h1 : (w 0).val < 3 := (w 0).isLt
        have hq : ((w 0).val + 3 * (encode d (fun s => w s.succ)).val) / 3 =
            (encode d (fun s => w s.succ)).val := by
          omega
        rw [hq]
      have hih := ih (fun s => w s.succ) r'
      apply Fin.ext
      dsimp [decode, encode] at hih ⊢
      rw [hdiv]
      exact congrArg Fin.val hih

lemma encode_decode (d : Nat) (c : Fin (3 ^ d)) :
    encode d (decode d c) = c := by
  induction d with
  | zero =>
    apply Fin.ext
    have hc : c.val < 1 := Nat.lt_of_lt_of_eq c.isLt (Nat.pow_zero 3)
    dsimp [encode]
    omega
  | succ d ih =>
    let c' : Fin (3 ^ d) := ⟨c.val / 3, by
      have hc : c.val < 3 ^ (d + 1) := c.isLt
      have hpow : 3 ^ (d + 1) = 3 ^ d * 3 := Nat.pow_succ 3 d
      omega⟩
    have hfun : (fun r : Fin d => decode (d + 1) c r.succ) = decode d c' := by
      funext r
      apply Fin.ext
      dsimp [decode, c']
      have hdiv : c.val / 3 ^ (r.val + 1) = c.val / 3 / 3 ^ r.val := by
        have hpow : 3 ^ (r.val + 1) = 3 * 3 ^ r.val := Nat.pow_succ'
        rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [hdiv]
    have hih := ih c'
    apply Fin.ext
    dsimp [encode]
    rw [hfun, hih]
    dsimp [decode, c']
    omega

lemma decode_injective (d : Nat) {c₁ c₂ : Fin (3 ^ d)}
    (h : ∀ r : Fin d, decode d c₁ r = decode d c₂ r) : c₁ = c₂ := by
  have hf : decode d c₁ = decode d c₂ := funext h
  rw [← encode_decode d c₁, ← encode_decode d c₂, hf]

def targetBit {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) (c : Fin (3 ^ d)) (j : Fin m) : Bool :=
  if h : c.val < u then A ⟨c.val, h⟩ j else false

lemma targetBit_of_lt {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool)
    (c : Fin (3 ^ d)) (hc : c.val < u) (j : Fin m) :
    targetBit d A c j = A ⟨c.val, hc⟩ j := by
  simp [targetBit, hc]

lemma targetBit_of_not_lt {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool)
    (c : Fin (3 ^ d)) (hc : ¬ c.val < u) (j : Fin m) :
    targetBit d A c j = false := by
  simp [targetBit, hc]

def forcedColor (d : Nat) (c : Fin (3 ^ d)) : Nat → Fin 3
  | 0 => 2
  | r + 1 =>
    if h : r < d then
      pickAvoid (forcedColor d c r) (decode d c ⟨r, h⟩)
    else 2

lemma forcedColor_succ (d : Nat) (c : Fin (3 ^ d)) (r : Fin d) :
    forcedColor d c (r.val + 1) = pickAvoid (forcedColor d c r.val) (decode d c r) := by
  simp [forcedColor, r.isLt]

lemma forcedColor_succ_ne_prev (d : Nat) (c : Fin (3 ^ d)) (r : Fin d) :
    forcedColor d c (r.val + 1) ≠ forcedColor d c r.val := by
  rw [forcedColor_succ]
  exact pickAvoid_ne_left _ _

lemma forcedColor_succ_ne_decode (d : Nat) (c : Fin (3 ^ d)) (r : Fin d) :
    forcedColor d c (r.val + 1) ≠ decode d c r := by
  rw [forcedColor_succ]
  exact pickAvoid_ne_right _ _

inductive TermV (d m : Nat) where
  | pal (c : Fin 3)
  | sel (r : Fin d)
  | flag (j : Fin m)
  | pathInit (j : Fin m) (c : Fin (3 ^ d))
  | pathStep (j : Fin m) (c : Fin (3 ^ d)) (r : Fin d) (s : Fin 3)
  | pathEnd (j : Fin m) (c : Fin (3 ^ d))
deriving DecidableEq

def termVEquivSum (d m : Nat) :
    TermV d m ≃ (Fin 3 ⊕ Fin d) ⊕ (Fin m × (Unit ⊕ (Fin (3 ^ d) × ((Unit ⊕ (Fin d × Fin 3)) ⊕ Unit)))) where
  toFun
    | .pal c => Sum.inl (Sum.inl c)
    | .sel r => Sum.inl (Sum.inr r)
    | .flag j => Sum.inr (j, Sum.inl ())
    | .pathInit j c => Sum.inr (j, Sum.inr (c, Sum.inl (Sum.inl ())))
    | .pathStep j c r s => Sum.inr (j, Sum.inr (c, Sum.inl (Sum.inr (r, s))))
    | .pathEnd j c => Sum.inr (j, Sum.inr (c, Sum.inr ()))
  invFun
    | Sum.inl (Sum.inl c) => .pal c
    | Sum.inl (Sum.inr r) => .sel r
    | Sum.inr (j, Sum.inl ()) => .flag j
    | Sum.inr (j, Sum.inr (c, Sum.inl (Sum.inl ()))) => .pathInit j c
    | Sum.inr (j, Sum.inr (c, Sum.inl (Sum.inr (r, s)))) => .pathStep j c r s
    | Sum.inr (j, Sum.inr (c, Sum.inr ())) => .pathEnd j c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (c | r) | ⟨j, u | ⟨c, (u | ⟨r, s⟩) | u⟩⟩
    · rfl
    · rfl
    · cases u; rfl
    · cases u; rfl
    · rfl
    · cases u; rfl

instance instFintypeTermV (d m : Nat) : Fintype (TermV d m) :=
  Fintype.ofEquiv _ (termVEquivSum d m).symm

lemma card_termV (d m : Nat) :
    Fintype.card (TermV d m) = d + 3 + m * (1 + 3 ^ d * (3 * d + 2)) := by
  rw [Fintype.card_congr (termVEquivSum d m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

lemma card_termV_le (d m : Nat) :
    Fintype.card (TermV d m) ≤ d + 3 + m * (1 + 3 ^ d * (3 * d + 4)) := by
  rw [card_termV]
  have h1 : 3 * d + 2 ≤ 3 * d + 4 := by omega
  have h2 : 3 ^ d * (3 * d + 2) ≤ 3 ^ d * (3 * d + 4) := Nat.mul_le_mul_left _ h1
  have h3 : 1 + 3 ^ d * (3 * d + 2) ≤ 1 + 3 ^ d * (3 * d + 4) := Nat.add_le_add_left h2 1
  have h4 : m * (1 + 3 ^ d * (3 * d + 2)) ≤ m * (1 + 3 ^ d * (3 * d + 4)) := Nat.mul_le_mul_left _ h3
  omega

def DTerm (d m : Nat) : Finset (TermV d m) :=
  (Finset.univ.image TermV.pal) ∪ (Finset.univ.image TermV.sel)

lemma mem_DTerm {d m : Nat} (t : TermV d m) :
    t ∈ DTerm d m ↔ (∃ c : Fin 3, t = TermV.pal c) ∨ (∃ r : Fin d, t = TermV.sel r) := by
  simp [DTerm, eq_comm]

lemma card_DTerm_le (d m : Nat) : (DTerm d m).card ≤ d + 3 := by
  calc
    (DTerm d m).card ≤ (Finset.univ.image (TermV.pal (d := d) (m := m))).card +
        (Finset.univ.image (TermV.sel (d := d) (m := m))).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin 3)).card + (Finset.univ : Finset (Fin d)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 3 + d := by simp
    _ = d + 3 := by omega

def chainVert {d m : Nat} (j : Fin m) (c : Fin (3 ^ d)) (r : Nat) (hr : r ≤ d) : TermV d m :=
  if h : r = 0 then TermV.pathInit j c
  else TermV.pathStep j c ⟨r - 1, by omega⟩ 2

lemma chainVert_zero {d m : Nat} (j : Fin m) (c : Fin (3 ^ d)) :
    chainVert j c 0 (Nat.zero_le d) = TermV.pathInit j c := by
  simp [chainVert]

lemma chainVert_succ {d m : Nat} (j : Fin m) (c : Fin (3 ^ d)) (r : Fin d) :
    chainVert j c (r.val + 1) r.isLt = TermV.pathStep j c r 2 := by
  simp [chainVert]

def parentV {d m : Nat} : TermV d m ⊕ Fin m → Option (TermV d m ⊕ Fin m)
  | Sum.inr j => some (Sum.inl (TermV.flag j))
  | Sum.inl (TermV.pathInit j _) => some (Sum.inl (TermV.flag j))
  | Sum.inl (TermV.pathStep j c r s) =>
    match s with
    | ⟨0, _⟩ => some (Sum.inl (chainVert j c r.val (Nat.le_of_lt r.isLt)))
    | ⟨1, _⟩ => some (Sum.inl (TermV.pathStep j c r 0))
    | ⟨2, _⟩ => some (Sum.inl (TermV.pathStep j c r 1))
  | Sum.inl (TermV.pathEnd j c) => some (Sum.inl (chainVert j c d (le_refl d)))
  | _ => none

def depthV {d m : Nat} : TermV d m ⊕ Fin m → Nat
  | Sum.inl (TermV.flag _) => 0
  | Sum.inr _ => 1
  | Sum.inl (TermV.pathInit _ _) => 1
  | Sum.inl (TermV.pathStep _ _ r s) => 3 * r.val + s.val + 2
  | Sum.inl (TermV.pathEnd _ _) => 3 * d + 2
  | Sum.inl (TermV.pal _) => 0
  | Sum.inl (TermV.sel _) => 0

lemma depthV_chainVert {d m : Nat} (j : Fin m) (c : Fin (3 ^ d)) (r : Nat) (hr : r ≤ d) :
    depthV (Sum.inl (chainVert j c r hr)) = 3 * r + 1 := by
  dsimp [chainVert]
  split_ifs with h
  · subst h
    rfl
  · dsimp [depthV]
    omega

lemma depthV_parent_lt {d m : Nat} {x y : TermV d m ⊕ Fin m} (h : parentV x = some y) :
    depthV y < depthV x := by
  cases x with
  | inr j =>
    simp only [parentV, Option.some.injEq] at h
    subst h
    dsimp [depthV]
    omega
  | inl t =>
    cases t with
    | pal _ => simp [parentV] at h
    | sel _ => simp [parentV] at h
    | flag _ => simp [parentV] at h
    | pathInit j c =>
      simp only [parentV, Option.some.injEq] at h
      subst h
      dsimp [depthV]
      omega
    | pathStep j c r s =>
      match s with
      | ⟨0, _⟩ =>
        simp only [parentV, Option.some.injEq] at h
        subst h
        rw [depthV_chainVert]
        dsimp [depthV]
        omega
      | ⟨1, _⟩ =>
        simp only [parentV, Option.some.injEq] at h
        subst h
        dsimp [depthV]
        omega
      | ⟨2, _⟩ =>
        simp only [parentV, Option.some.injEq] at h
        subst h
        dsimp [depthV]
        omega
    | pathEnd j c =>
      simp only [parentV, Option.some.injEq] at h
      subst h
      rw [depthV_chainVert]
      dsimp [depthV]
      omega

lemma parentV_ne_inr {d m : Nat} (x : TermV d m ⊕ Fin m) (j : Fin m) :
    parentV x ≠ some (Sum.inr j) := by
  cases x with
  | inr _ => simp [parentV]
  | inl t =>
    cases t with
    | pal _ => simp [parentV]
    | sel _ => simp [parentV]
    | flag _ => simp [parentV]
    | pathInit _ _ => simp [parentV]
    | pathStep _ _ _ s =>
      match s with
      | ⟨0, _⟩ => simp [parentV]
      | ⟨1, _⟩ => simp [parentV]
      | ⟨2, _⟩ => simp [parentV]
    | pathEnd _ _ => simp [parentV]

def relD {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) :
    (TermV d m ⊕ Fin m) → (TermV d m ⊕ Fin m) → Prop
  | Sum.inl (TermV.pal c₁), Sum.inl (TermV.pal c₂) => c₁ ≠ c₂
  | Sum.inl (TermV.flag _), Sum.inl (TermV.pal c) => c = 2
  | Sum.inr _, Sum.inl (TermV.pal c) => c = 0 ∨ c = 2
  | Sum.inl (TermV.pathInit j c), Sum.inl (TermV.pal γ) => γ = goodColor (targetBit d A c j)
  | Sum.inl (TermV.pathStep _ c r s), Sum.inl (TermV.pal γ) =>
    (s = 0 ∧ γ = pickAvoid (forcedColor d c r.val) (forcedColor d c (r.val + 1))) ∨
    (s = 2 ∧ γ = decode d c r)
  | Sum.inl (TermV.pathStep _ _ r s), Sum.inl (TermV.sel r') => s = 1 ∧ r' = r
  | Sum.inl (TermV.pathEnd _ c), Sum.inl (TermV.pal γ) => γ ≠ forcedColor d c d
  | _, _ => False

lemma relD_mem_D {u m : Nat} {d : Nat} {A : Fin u → Fin m → Bool} {x y : TermV d m ⊕ Fin m}
    (h : relD d A x y) : ∃ t : TermV d m, y = Sum.inl t ∧ t ∈ DTerm d m := by
  cases x with
  | inr j =>
    cases y with
    | inr _ => exact False.elim h
    | inl ty =>
      cases ty with
      | pal γ => exact ⟨TermV.pal γ, rfl, (mem_DTerm _).mpr (Or.inl ⟨γ, rfl⟩)⟩
      | _ => exact False.elim h
  | inl tx =>
    cases tx <;> cases y with
    | inr _ => exact False.elim h
    | inl ty =>
      cases ty with
      | pal γ => exact ⟨TermV.pal γ, rfl, (mem_DTerm _).mpr (Or.inl ⟨γ, rfl⟩)⟩
      | sel r => exact ⟨TermV.sel r, rfl, (mem_DTerm _).mpr (Or.inr ⟨r, rfl⟩)⟩
      | _ => exact False.elim h

lemma relD_irrefl {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) (x : TermV d m ⊕ Fin m) :
    ¬ relD d A x x := by
  cases x with
  | inr _ => intro h; exact h
  | inl t =>
    cases t with
    | pal c => exact fun h => h rfl
    | _ => intro h; exact h

def graphA {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) : SimpleGraph (TermV d m ⊕ Fin m) where
  Adj x y := (parentV x = some y ∨ parentV y = some x) ∨ (relD d A x y ∨ relD d A y x)
  symm := ⟨fun x y h => by
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h => by
    rcases h with (h | h) | (h | h)
    · exact Nat.lt_irrefl _ (depthV_parent_lt h)
    · exact Nat.lt_irrefl _ (depthV_parent_lt h)
    · exact relD_irrefl d A x h
    · exact relD_irrefl d A x h⟩

lemma acyclic_of_parent_depth {V W : Type*} [DecidableEq V] (H : SimpleGraph V)
    (f : V → W) (hf : Function.Injective f) (par : V → Option W) (dep : V → Nat)
    (hAdj : ∀ x y, H.Adj x y → par x = some (f y) ∨ par y = some (f x))
    (hDep : ∀ x y, par x = some (f y) → dep y < dep x) : H.IsAcyclic := by
  intro v₀ c hc
  have hne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image c.support.toFinset dep hne
  have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let p : H.Walk u u := c.rotate u hu
  have hp : p.IsCycle := hc.rotate hu
  have hdep_le : ∀ x ∈ p.support, dep x ≤ dep u := by
    intro x hx
    have hp_sup : p.support = u :: p.support.tail := by
      cases p <;> rfl
    rw [hp_sup, List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · exact le_refl _
    · have hx' : x ∈ c.support :=
        List.mem_of_mem_tail ((SimpleGraph.Walk.support_rotate c u hu).mem_iff.mp hx_tail)
      exact hu_max x (List.mem_toFinset.mpr hx')
  cases hp_eq : p with
  | nil => exact hp.ne_nil hp_eq
  | @cons _ a _ h1 q =>
    cases hq_eq : q with
    | nil => exact H.loopless.irrefl u h1
    | @cons _ a' _ h1' q' =>
      have ha_mem : a ∈ p.support := by
        rw [hp_eq]
        simp
      have hpa : par u = some (f a) := by
        rcases hAdj u a h1 with h | h
        · exact h
        · exact False.elim ((Nat.not_lt.mpr (hdep_le a ha_mem)) (hDep a u h))
      cases hrev : p.reverse with
      | nil =>
        have hlen : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
        rw [hrev, hp_eq, hq_eq] at hlen
        simp at hlen
      | @cons _ b _ h2 r =>
        have hb_rev : b ∈ p.reverse.support := by
          rw [hrev]
          simp
        have hb_mem : b ∈ p.support := by
          rw [SimpleGraph.Walk.support_reverse] at hb_rev
          exact List.mem_reverse.mp hb_rev
        have hpb : par u = some (f b) := by
          rcases hAdj u b h2 with h | h
          · exact h
          · exact False.elim ((Nat.not_lt.mpr (hdep_le b hb_mem)) (hDep b u h))
        have hab : a = b := hf (Option.some.inj (hpa.symm.trans hpb))
        have hnodup : p.edges.Nodup := hp.edges_nodup
        have hedges_eq : p.edges = s(u, a) :: s(a, a') :: q'.edges := by
          rw [hp_eq, hq_eq]
          rfl
        have hrev_edges : p.edges.reverse = s(u, b) :: r.edges := by
          rw [← SimpleGraph.Walk.edges_reverse, hrev]
          rfl
        have hlast_mem : s(u, b) ∈ (s(a, a') :: q'.edges) := by
          have hrev_cons : (s(u, a) :: s(a, a') :: q'.edges).reverse =
              (s(a, a') :: q'.edges).reverse ++ [s(u, a)] := by
            simp
          have hhead : (s(u, a) :: s(a, a') :: q'.edges).reverse.head? = some s(u, b) := by
            rw [← hedges_eq, hrev_edges]
            rfl
          rw [hrev_cons] at hhead
          have hne_sub : (s(a, a') :: q'.edges).reverse ≠ [] := by simp
          rw [List.head?_append_of_ne_nil _ hne_sub] at hhead
          have hmem_sub : s(u, b) ∈ (s(a, a') :: q'.edges).reverse := List.mem_of_head? hhead
          exact List.mem_reverse.mp hmem_sub
        rw [hedges_eq, List.nodup_cons] at hnodup
        rw [← hab] at hlast_mem
        exact hnodup.1 hlast_mem

lemma graphA_induce_acyclic {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) :
    ((graphA d A).induce {v | Sum.elim (fun i => i ∉ DTerm d m) (fun _ => True) v}).IsAcyclic := by
  let S : Set (TermV d m ⊕ Fin m) := {v | Sum.elim (fun i => i ∉ DTerm d m) (fun _ => True) v}
  refine acyclic_of_parent_depth ((graphA d A).induce S) Subtype.val Subtype.val_injective
    (fun x => parentV x.val) (fun x => depthV x.val) ?_ ?_
  · intro x y hxy
    have hnotD : ∀ z : {v // v ∈ S}, ¬ ∃ t : TermV d m, z.val = Sum.inl t ∧ t ∈ DTerm d m := by
      intro z hz
      rcases hz with ⟨t, ht, hmem⟩
      have hzS : Sum.elim (fun i => i ∉ DTerm d m) (fun _ => True) z.val := z.property
      rw [ht] at hzS
      exact hzS hmem
    rcases hxy with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hnotD y (relD_mem_D h))
    · exact False.elim (hnotD x (relD_mem_D h))
  · intro x y h
    exact depthV_parent_lt h

lemma graphA_not_adj_inr_inr {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) (i j : Fin m) :
    ¬ (graphA d A).Adj (Sum.inr i) (Sum.inr j) := by
  intro h
  rcases h with (h | h) | (h | h)
  · exact parentV_ne_inr _ _ h
  · exact parentV_ne_inr _ _ h
  · rcases relD_mem_D h with ⟨t, ht, _⟩
    cases ht
  · rcases relD_mem_D h with ⟨t, ht, _⟩
    cases ht

lemma graphA_adj_inr_inl_iff {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) (j : Fin m) (t : TermV d m) :
    (graphA d A).Adj (Sum.inr j) (Sum.inl t) ↔
      t = TermV.flag j ∨ t = TermV.pal 0 ∨ t = TermV.pal 2 := by
  constructor
  · intro h
    rcases h with (h | h) | (h | h)
    · simp only [parentV, Option.some.injEq, Sum.inl.injEq] at h
      exact Or.inl h.symm
    · exact False.elim (parentV_ne_inr _ _ h)
    · cases t with
      | pal c =>
        dsimp [relD] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | _ => exact False.elim h
    · rcases relD_mem_D h with ⟨_, ht, _⟩
      cases ht
  · intro h
    rcases h with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inr (Or.inl (Or.inr rfl))

def ProperTerm {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) (x : TermV d m → Fin 3) : Prop :=
  ∀ a b : TermV d m, (graphA d A).Adj (Sum.inl a) (Sum.inl b) → x a ≠ x b

lemma properTerm_pal_inj {u m : Nat} {d : Nat} {A : Fin u → Fin m → Bool} {x : TermV d m → Fin 3}
    (hx : ProperTerm d A x) : Function.Injective (fun c : Fin 3 => x (TermV.pal c)) := by
  intro c₁ c₂ h
  by_contra hne
  have hadj : (graphA d A).Adj (Sum.inl (TermV.pal c₁)) (Sum.inl (TermV.pal c₂)) :=
    Or.inr (Or.inl hne)
  exact hx _ _ hadj h

lemma normalized_chain_forced {u m : Nat} {d : Nat} {A : Fin u → Fin m → Bool} {y : TermV d m → Fin 3}
    (hy : ProperTerm d A y) (hpal : ∀ c : Fin 3, y (TermV.pal c) = c)
    (j : Fin m) (c : Fin (3 ^ d))
    (hflag : y (TermV.flag j) = wrongColor (targetBit d A c j))
    (hsel : ∀ r : Fin d, y (TermV.sel r) = decode d c r) :
    ∀ r (hr : r ≤ d), y (chainVert j c r hr) = forcedColor d c r := by
  intro r
  induction r with
  | zero =>
    intro hr
    rw [chainVert_zero]
    dsimp [forcedColor]
    have h1 : y (TermV.pathInit j c) ≠ wrongColor (targetBit d A c j) := by
      rw [← hflag]
      exact hy _ _ (Or.inl (Or.inl rfl))
    have h2 : y (TermV.pathInit j c) ≠ goodColor (targetBit d A c j) := by
      rw [← hpal (goodColor (targetBit d A c j))]
      exact hy _ _ (Or.inr (Or.inl rfl))
    exact fin3_two_of_ne_colors _ _ h1 h2
  | succ r ih =>
    intro hr
    let ri : Fin d := ⟨r, hr⟩
    have hprev : y (chainVert j c r (Nat.le_of_lt hr)) = forcedColor d c r := ih (Nat.le_of_lt hr)
    let c_in := forcedColor d c r
    let w_r := decode d c ri
    let a_r := forcedColor d c (r + 1)
    let q_r := pickAvoid c_in a_r
    let b_r := pickAvoid w_r a_r
    have ha_ne_cin : a_r ≠ c_in := forcedColor_succ_ne_prev d c ri
    have ha_ne_wr : a_r ≠ w_r := forcedColor_succ_ne_decode d c ri
    have hq_ne_cin : q_r ≠ c_in := pickAvoid_ne_left c_in a_r
    have hq_ne_a : q_r ≠ a_r := pickAvoid_ne_right c_in a_r
    have hb_ne_wr : b_r ≠ w_r := pickAvoid_ne_left w_r a_r
    have hb_ne_a : b_r ≠ a_r := pickAvoid_ne_right w_r a_r
    have hz_adj_prev : (graphA d A).Adj (Sum.inl (TermV.pathStep j c ri 0))
        (Sum.inl (chainVert j c r (Nat.le_of_lt hr))) :=
      Or.inl (Or.inl rfl)
    have hz_adj_pal : (graphA d A).Adj (Sum.inl (TermV.pathStep j c ri 0))
        (Sum.inl (TermV.pal q_r)) :=
      Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have hz_eq : y (TermV.pathStep j c ri 0) = a_r := by
      have h1 : y (TermV.pathStep j c ri 0) ≠ c_in := by
        dsimp only [c_in]
        rw [← hprev]
        exact hy _ _ hz_adj_prev
      have h2 : y (TermV.pathStep j c ri 0) ≠ q_r := by
        rw [← hpal q_r]
        exact hy _ _ hz_adj_pal
      exact fin3_eq_of_ne_ne c_in q_r _ a_r hq_ne_cin.symm h1 h2 ha_ne_cin hq_ne_a.symm
    have ht_adj_z : (graphA d A).Adj (Sum.inl (TermV.pathStep j c ri 1))
        (Sum.inl (TermV.pathStep j c ri 0)) :=
      Or.inl (Or.inl rfl)
    have ht_adj_sel : (graphA d A).Adj (Sum.inl (TermV.pathStep j c ri 1))
        (Sum.inl (TermV.sel ri)) :=
      Or.inr (Or.inl ⟨rfl, rfl⟩)
    have ht_eq : y (TermV.pathStep j c ri 1) = b_r := by
      have h1 : y (TermV.pathStep j c ri 1) ≠ a_r := by
        rw [← hz_eq]
        exact hy _ _ ht_adj_z
      have h2 : y (TermV.pathStep j c ri 1) ≠ w_r := by
        dsimp only [w_r]
        rw [← hsel ri]
        exact hy _ _ ht_adj_sel
      exact fin3_eq_of_ne_ne a_r w_r _ b_r ha_ne_wr h1 h2 hb_ne_a hb_ne_wr
    have hv_adj_t : (graphA d A).Adj (Sum.inl (TermV.pathStep j c ri 2))
        (Sum.inl (TermV.pathStep j c ri 1)) :=
      Or.inl (Or.inl rfl)
    have hv_adj_pal : (graphA d A).Adj (Sum.inl (TermV.pathStep j c ri 2))
        (Sum.inl (TermV.pal w_r)) :=
      Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
    have hv_eq : y (TermV.pathStep j c ri 2) = a_r := by
      have h1 : y (TermV.pathStep j c ri 2) ≠ b_r := by
        rw [← ht_eq]
        exact hy _ _ hv_adj_t
      have h2 : y (TermV.pathStep j c ri 2) ≠ w_r := by
        rw [← hpal w_r]
        exact hy _ _ hv_adj_pal
      exact fin3_eq_of_ne_ne b_r w_r _ a_r hb_ne_wr h1 h2 hb_ne_a.symm ha_ne_wr
    rw [chainVert_succ j c ri]
    exact hv_eq

lemma normalized_sound {u m : Nat} {d : Nat} {A : Fin u → Fin m → Bool} {y : TermV d m → Fin 3}
    (hy : ProperTerm d A y) (hpal : ∀ c : Fin 3, y (TermV.pal c) = c) (j : Fin m) :
    y (TermV.flag j) = goodColor (targetBit d A (encode d (fun r => y (TermV.sel r))) j) := by
  let c := encode d (fun r => y (TermV.sel r))
  have hnot2 : y (TermV.flag j) ≠ 2 := by
    rw [← hpal 2]
    exact hy _ _ (Or.inr (Or.inl rfl))
  rcases fin3_eq_wrong_or_good (targetBit d A c j) (y (TermV.flag j)) hnot2 with hbad | hgood
  · exfalso
    have hsel : ∀ r : Fin d, y (TermV.sel r) = decode d c r := fun r =>
      (decode_encode d (fun s => y (TermV.sel s)) r).symm
    have hlast : y (chainVert j c d (le_refl d)) = forcedColor d c d :=
      normalized_chain_forced hy hpal j c hbad hsel d (le_refl d)
    have hend : y (TermV.pathEnd j c) = forcedColor d c d := by
      by_contra hne
      have hadj : (graphA d A).Adj (Sum.inl (TermV.pathEnd j c))
          (Sum.inl (TermV.pal (y (TermV.pathEnd j c)))) :=
        Or.inr (Or.inl hne)
      have hdiff := hy _ _ hadj
      rw [hpal] at hdiff
      exact hdiff rfl
    have hadj_end : (graphA d A).Adj (Sum.inl (TermV.pathEnd j c))
        (Sum.inl (chainVert j c d (le_refl d))) :=
      Or.inl (Or.inl rfl)
    have hdiff := hy _ _ hadj_end
    rw [hend, hlast] at hdiff
    exact hdiff rfl
  · exact hgood

def PrefValid (d : Nat) (c : Fin (3 ^ d)) (b : Bool) (flagVal : Fin 3) (selVal : Fin d → Fin 3)
    (r : Nat) (pInit : Fin 3) (pStep : Fin d → Fin 3 → Fin 3) : Prop :=
  pInit ≠ flagVal ∧ pInit ≠ goodColor b ∧
  ∀ i : Fin d, i.val < r →
    let prevCol := if h : i.val = 0 then pInit else pStep ⟨i.val - 1, by omega⟩ 2
    pStep i 0 ≠ prevCol ∧
    pStep i 0 ≠ pickAvoid (forcedColor d c i.val) (forcedColor d c (i.val + 1)) ∧
    pStep i 1 ≠ pStep i 0 ∧
    pStep i 1 ≠ selVal i ∧
    pStep i 2 ≠ pStep i 1 ∧
    pStep i 2 ≠ decode d c i

def valAt (d : Nat) (r : Nat) (hr : r ≤ d) (pInit : Fin 3) (pStep : Fin d → Fin 3 → Fin 3) : Fin 3 :=
  if h : r = 0 then pInit else pStep ⟨r - 1, by omega⟩ 2

def Reach (d : Nat) (c : Fin (3 ^ d)) (b : Bool) (flagVal : Fin 3) (selVal : Fin d → Fin 3)
    (r : Nat) (hr : r ≤ d) (γ : Fin 3) : Prop :=
  ∃ pInit pStep, PrefValid d c b flagVal selVal r pInit pStep ∧ valAt d r hr pInit pStep = γ

lemma reach_step {d : Nat} {c : Fin (3 ^ d)} {b : Bool} {flagVal : Fin 3} {selVal : Fin d → Fin 3}
    {r : Nat} (hr : r < d) {γ z t v : Fin 3}
    (hR : Reach d c b flagVal selVal r (Nat.le_of_lt hr) γ)
    (hz1 : z ≠ γ) (hz2 : z ≠ pickAvoid (forcedColor d c r) (forcedColor d c (r + 1)))
    (ht1 : t ≠ z) (ht2 : t ≠ selVal ⟨r, hr⟩)
    (hv1 : v ≠ t) (hv2 : v ≠ decode d c ⟨r, hr⟩) :
    Reach d c b flagVal selVal (r + 1) hr v := by
  rcases hR with ⟨pInit, pStep, ⟨hpi1, hpi2, hps⟩, hval⟩
  let i₀ : Fin d := ⟨r, hr⟩
  let pStep' : Fin d → Fin 3 → Fin 3 := fun i s =>
    if i = i₀ then
      if s = 0 then z else if s = 1 then t else v
    else pStep i s
  refine ⟨pInit, pStep', ⟨hpi1, hpi2, ?_⟩, ?_⟩
  · intro i hi
    by_cases hlt : i.val < r
    · have hne : i ≠ i₀ := fun heq => by
        have := congrArg Fin.val heq
        dsimp [i₀] at this
        omega
      have hprev_eq : (if h : i.val = 0 then pInit else pStep' ⟨i.val - 1, by omega⟩ 2) =
          (if h : i.val = 0 then pInit else pStep ⟨i.val - 1, by omega⟩ 2) := by
        split_ifs with h0
        · rfl
        · have hne' : (⟨i.val - 1, by omega⟩ : Fin d) ≠ i₀ := fun heq => by
            have := congrArg Fin.val heq
            dsimp [i₀] at this
            omega
          simp [pStep', hne']
      have h0 : pStep' i 0 = pStep i 0 := by simp [pStep', hne]
      have h1 : pStep' i 1 = pStep i 1 := by simp [pStep', hne]
      have h2 : pStep' i 2 = pStep i 2 := by simp [pStep', hne]
      have hold := hps i hlt
      dsimp only at hold ⊢
      rw [hprev_eq, h0, h1, h2]
      exact hold
    · have heq_val : i.val = r := by omega
      have hi_eq : i = i₀ := Fin.ext heq_val
      subst hi_eq
      have hprev_eq : (if h : r = 0 then pInit else pStep' ⟨r - 1, by omega⟩ 2) = γ := by
        rw [← hval]
        dsimp [valAt]
        split_ifs with h0
        · rfl
        · have hne' : (⟨r - 1, by omega⟩ : Fin d) ≠ i₀ := fun heq => by
            have := congrArg Fin.val heq
            dsimp [i₀] at this
            omega
          simp [pStep', hne']
      have h0 : pStep' i₀ 0 = z := by simp [pStep']
      have h1 : pStep' i₀ 1 = t := by
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        simp [pStep', h10]
      have h2 : pStep' i₀ 2 = v := by
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp [pStep', h20, h21]
      dsimp only
      rw [hprev_eq, h0, h1, h2]
      exact ⟨hz1, hz2, ht1, ht2, hv1, hv2⟩
  · dsimp [valAt]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp [pStep', i₀, h20, h21]

lemma reach_invariant (d : Nat) (c : Fin (3 ^ d)) (b : Bool) (flagVal : Fin 3)
    (hflag : flagVal ≠ 2) (selVal : Fin d → Fin 3) :
    ∀ r (hr : r ≤ d),
      ((flagVal = goodColor b ∨ ∃ i : Fin d, i.val < r ∧ selVal i ≠ decode d c i) →
        ∃ γ₁ γ₂ : Fin 3, γ₁ ≠ γ₂ ∧
          Reach d c b flagVal selVal r hr γ₁ ∧ Reach d c b flagVal selVal r hr γ₂) ∧
      ((flagVal ≠ goodColor b ∧ ∀ i : Fin d, i.val < r → selVal i = decode d c i) →
        Reach d c b flagVal selVal r hr (forcedColor d c r)) := by
  intro r
  induction r with
  | zero =>
    intro hr
    constructor
    · intro h
      have hfg : flagVal = goodColor b := by
        rcases h with h | ⟨i, hi, _⟩
        · exact h
        · omega
      refine ⟨wrongColor b, 2, wrongColor_ne_two b, ?_, ?_⟩
      · refine ⟨wrongColor b, fun _ _ => 0, ⟨?_, wrongColor_ne_goodColor b, fun i hi => by omega⟩, rfl⟩
        rw [hfg]
        exact wrongColor_ne_goodColor b
      · refine ⟨2, fun _ _ => 0, ⟨?_, (goodColor_ne_two b).symm, fun i hi => by omega⟩, rfl⟩
        rw [hfg]
        exact (goodColor_ne_two b).symm
    · intro ⟨hfg, _⟩
      have hfw : flagVal = wrongColor b := by
        rcases fin3_eq_wrong_or_good b flagVal hflag with h | h
        · exact h
        · exact False.elim (hfg h)
      refine ⟨2, fun _ _ => 0, ⟨?_, (goodColor_ne_two b).symm, fun i hi => by omega⟩, rfl⟩
      rw [hfw]
      exact (wrongColor_ne_two b).symm
  | succ r ih =>
    intro hr
    have hr_le : r ≤ d := Nat.le_of_lt hr
    obtain ⟨ih1, ih2⟩ := ih hr_le
    let i₀ : Fin d := ⟨r, hr⟩
    let c_in := forcedColor d c r
    let w_r := decode d c i₀
    let a_r := forcedColor d c (r + 1)
    let q_r := pickAvoid c_in a_r
    let b_r := pickAvoid w_r a_r
    have ha_ne_cin : a_r ≠ c_in := forcedColor_succ_ne_prev d c i₀
    have ha_ne_wr : a_r ≠ w_r := forcedColor_succ_ne_decode d c i₀
    have hq_ne_a : q_r ≠ a_r := pickAvoid_ne_right c_in a_r
    have hb_ne_wr : b_r ≠ w_r := pickAvoid_ne_left w_r a_r
    have hb_ne_a : b_r ≠ a_r := pickAvoid_ne_right w_r a_r
    constructor
    · intro h
      by_cases hearly : flagVal = goodColor b ∨ ∃ i : Fin d, i.val < r ∧ selVal i ≠ decode d c i
      · obtain ⟨γ₁, γ₂, hne, hR₁, hR₂⟩ := ih1 hearly
        have hstep_to : ∀ v : Fin 3, v ≠ w_r → Reach d c b flagVal selVal (r + 1) hr v := by
          intro v hv
          let t := pickAvoid (selVal i₀) v
          let z := pickAvoid q_r t
          rcases fin3_ne_of_two γ₁ γ₂ z hne with hγ | hγ
          · exact reach_step hr hR₁ hγ.symm (pickAvoid_ne_left q_r t)
              (pickAvoid_ne_right q_r t).symm (pickAvoid_ne_left (selVal i₀) v)
              (pickAvoid_ne_right (selVal i₀) v).symm hv
          · exact reach_step hr hR₂ hγ.symm (pickAvoid_ne_left q_r t)
              (pickAvoid_ne_right q_r t).symm (pickAvoid_ne_left (selVal i₀) v)
              (pickAvoid_ne_right (selVal i₀) v).symm hv
        exact ⟨a_r, b_r, hb_ne_a.symm, hstep_to a_r ha_ne_wr, hstep_to b_r hb_ne_wr⟩
      · have hfg : flagVal ≠ goodColor b := fun hf => hearly (Or.inl hf)
        have hprev_eq : ∀ i : Fin d, i.val < r → selVal i = decode d c i := by
          intro i hi
          by_contra hne
          exact hearly (Or.inr ⟨i, hi, hne⟩)
        have hcur_ne : selVal i₀ ≠ w_r := by
          rcases h with hf | ⟨i, hi, hne⟩
          · exact False.elim (hfg hf)
          · by_cases hilt : i.val < r
            · exact False.elim (hearly (Or.inr ⟨i, hilt, hne⟩))
            · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
              dsimp only [w_r]
              rw [← hi_eq]
              exact hne
        have hR : Reach d c b flagVal selVal r hr_le c_in := ih2 ⟨hfg, hprev_eq⟩
        refine ⟨a_r, b_r, hb_ne_a.symm, ?_, ?_⟩
        · exact reach_step hr hR ha_ne_cin hq_ne_a.symm ha_ne_wr.symm hcur_ne.symm ha_ne_wr ha_ne_wr
        · exact reach_step hr hR ha_ne_cin hq_ne_a.symm ha_ne_wr.symm hcur_ne.symm hb_ne_wr hb_ne_wr
    · intro ⟨hfg, hall⟩
      have hprev_eq : ∀ i : Fin d, i.val < r → selVal i = decode d c i := fun i hi =>
        hall i (Nat.lt_succ_of_lt hi)
      have hcur_eq : selVal i₀ = w_r := hall i₀ (Nat.lt_succ_self r)
      have hR : Reach d c b flagVal selVal r hr_le c_in := ih2 ⟨hfg, hprev_eq⟩
      refine reach_step hr hR ha_ne_cin hq_ne_a.symm hb_ne_a ?_ hb_ne_a.symm ha_ne_wr
      rw [hcur_eq]
      exact hb_ne_wr

lemma exists_path_coloring (d : Nat) (c : Fin (3 ^ d)) (b : Bool) (flagVal : Fin 3)
    (hflag : flagVal ≠ 2) (selVal : Fin d → Fin 3)
    (hmiss : flagVal = goodColor b ∨ ∃ i : Fin d, selVal i ≠ decode d c i) :
    ∃ (pInit : Fin 3) (pStep : Fin d → Fin 3 → Fin 3) (pEnd : Fin 3),
      PrefValid d c b flagVal selVal d pInit pStep ∧
      pEnd ≠ valAt d d (le_refl d) pInit pStep ∧
      pEnd = forcedColor d c d := by
  have hmiss' : flagVal = goodColor b ∨ ∃ i : Fin d, i.val < d ∧ selVal i ≠ decode d c i := by
    rcases hmiss with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, i.isLt, hi⟩
  obtain ⟨γ₁, γ₂, hne, hR₁, hR₂⟩ := (reach_invariant d c b flagVal hflag selVal d (le_refl d)).1 hmiss'
  rcases fin3_ne_of_two γ₁ γ₂ (forcedColor d c d) hne with hγ | hγ
  · rcases hR₁ with ⟨pInit, pStep, hv, hval⟩
    exact ⟨pInit, pStep, forcedColor d c d, hv, by rw [hval]; exact hγ.symm, rfl⟩
  · rcases hR₂ with ⟨pInit, pStep, hv, hval⟩
    exact ⟨pInit, pStep, forcedColor d c d, hv, by rw [hval]; exact hγ.symm, rfl⟩

lemma exists_properTerm_of_code {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) (c₀ : Fin (3 ^ d)) :
    ∃ x : TermV d m → Fin 3,
      ProperTerm d A x ∧
      (∀ γ : Fin 3, x (TermV.pal γ) = γ) ∧
      (∀ r : Fin d, x (TermV.sel r) = decode d c₀ r) ∧
      (∀ j : Fin m, x (TermV.flag j) = goodColor (targetBit d A c₀ j)) := by
  have hpath : ∀ (j : Fin m) (c : Fin (3 ^ d)),
      ∃ (pInit : Fin 3) (pStep : Fin d → Fin 3 → Fin 3) (pEnd : Fin 3),
        PrefValid d c (targetBit d A c j) (goodColor (targetBit d A c₀ j)) (decode d c₀) d pInit pStep ∧
        pEnd ≠ valAt d d (le_refl d) pInit pStep ∧
        pEnd = forcedColor d c d := by
    intro j c
    refine exists_path_coloring d c (targetBit d A c j) (goodColor (targetBit d A c₀ j))
      (goodColor_ne_two _) (decode d c₀) ?_
    by_cases hc : c = c₀
    · subst hc
      exact Or.inl rfl
    · right
      by_contra hall
      push Not at hall
      exact hc (decode_injective d (fun r => (hall r).symm))
  let pI : Fin m → Fin (3 ^ d) → Fin 3 := fun j c => Classical.choose (hpath j c)
  let pS : Fin m → Fin (3 ^ d) → Fin d → Fin 3 → Fin 3 :=
    fun j c => Classical.choose (Classical.choose_spec (hpath j c))
  let pE : Fin m → Fin (3 ^ d) → Fin 3 :=
    fun j c => Classical.choose (Classical.choose_spec (Classical.choose_spec (hpath j c)))
  have hpSpec : ∀ j c,
      PrefValid d c (targetBit d A c j) (goodColor (targetBit d A c₀ j)) (decode d c₀) d (pI j c) (pS j c) ∧
      pE j c ≠ valAt d d (le_refl d) (pI j c) (pS j c) ∧
      pE j c = forcedColor d c d := fun j c =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpath j c)))
  let x : TermV d m → Fin 3 := fun t =>
    match t with
    | .pal γ => γ
    | .sel r => decode d c₀ r
    | .flag j => goodColor (targetBit d A c₀ j)
    | .pathInit j c => pI j c
    | .pathStep j c r s => pS j c r s
    | .pathEnd j c => pE j c
  have hx_chain : ∀ j c r (hr : r ≤ d), x (chainVert j c r hr) = valAt d r hr (pI j c) (pS j c) := by
    intro j c r hr
    dsimp [chainVert, valAt]
    split_ifs <;> rfl
  have hpar_ne : ∀ a b : TermV d m, parentV (Sum.inl a) = some (Sum.inl b) → x a ≠ x b := by
    intro a b hpar
    cases a with
    | pal _ => simp [parentV] at hpar
    | sel _ => simp [parentV] at hpar
    | flag _ => simp [parentV] at hpar
    | pathInit j c =>
      simp only [parentV, Option.some.injEq, Sum.inl.injEq] at hpar
      subst hpar
      exact (hpSpec j c).1.1
    | pathStep j c r s =>
      have hstep := (hpSpec j c).1.2.2 r r.isLt
      match s with
      | ⟨0, _⟩ =>
        simp only [parentV, Option.some.injEq, Sum.inl.injEq] at hpar
        subst hpar
        rw [hx_chain]
        exact hstep.1
      | ⟨1, _⟩ =>
        simp only [parentV, Option.some.injEq, Sum.inl.injEq] at hpar
        subst hpar
        exact hstep.2.2.1
      | ⟨2, _⟩ =>
        simp only [parentV, Option.some.injEq, Sum.inl.injEq] at hpar
        subst hpar
        exact hstep.2.2.2.2.1
    | pathEnd j c =>
      simp only [parentV, Option.some.injEq, Sum.inl.injEq] at hpar
      subst hpar
      rw [hx_chain]
      exact (hpSpec j c).2.1
  have hrelD_ne : ∀ a b : TermV d m, relD d A (Sum.inl a) (Sum.inl b) → x a ≠ x b := by
    intro a b hrel
    cases a with
    | pal γ₁ =>
      cases b with
      | pal γ₂ => exact hrel
      | _ => exact False.elim hrel
    | sel _ =>
      cases b <;> exact False.elim hrel
    | flag j =>
      cases b with
      | pal γ =>
        dsimp [relD] at hrel
        subst hrel
        exact goodColor_ne_two _
      | _ => exact False.elim hrel
    | pathInit j c =>
      cases b with
      | pal γ =>
        dsimp [relD] at hrel
        subst hrel
        exact (hpSpec j c).1.2.1
      | _ => exact False.elim hrel
    | pathStep j c r s =>
      have hstep := (hpSpec j c).1.2.2 r r.isLt
      cases b with
      | pal γ =>
        dsimp [relD] at hrel
        rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hstep.2.1
        · exact hstep.2.2.2.2.2
      | sel r' =>
        dsimp [relD] at hrel
        rcases hrel with ⟨rfl, rfl⟩
        exact hstep.2.2.2.1
      | _ => exact False.elim hrel
    | pathEnd j c =>
      cases b with
      | pal γ =>
        dsimp [relD] at hrel
        dsimp [x]
        rw [(hpSpec j c).2.2]
        exact Ne.symm hrel
      | _ => exact False.elim hrel
  refine ⟨x, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  intro a b hadj
  rcases hadj with (h | h) | (h | h)
  · exact hpar_ne a b h
  · exact (hpar_ne b a h).symm
  · exact hrelD_ne a b h
  · exact (hrelD_ne b a h).symm

def extA {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) (S : Finset (Fin m)) (x : TermV d m → Fin 3) : Prop :=
  let keep : (TermV d m ⊕ Fin m) → Prop := Sum.elim (fun _ => True) (fun j => j ∈ S)
  ∃ c : (TermV d m ⊕ Fin m) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
    ∀ v w, keep v → keep w → (graphA d A).Adj v w → c v ≠ c w

lemma extA_iff_proper_and_false {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool)
    (S : Finset (Fin m)) (x : TermV d m → Fin 3) :
    extA d A S x ↔
      ProperTerm d A x ∧
      ∀ j ∈ S, x (TermV.flag j) = x (TermV.pal 0) := by
  constructor
  · rintro ⟨c, hcx, hprop⟩
    have hpt : ProperTerm d A x := fun a b hab => by
      rw [← hcx a, ← hcx b]
      exact hprop (Sum.inl a) (Sum.inl b) trivial trivial hab
    refine ⟨hpt, ?_⟩
    intro j hj
    have hpal_inj := properTerm_pal_inj hpt
    have h02 : x (TermV.pal 0) ≠ x (TermV.pal 2) := fun h => by
      have := hpal_inj h
      exact absurd this (by decide)
    have h12 : x (TermV.pal 1) ≠ x (TermV.pal 2) := fun h => by
      have := hpal_inj h
      exact absurd this (by decide)
    have h01 : x (TermV.pal 0) ≠ x (TermV.pal 1) := fun h => by
      have := hpal_inj h
      exact absurd this (by decide)
    have hc0 : c (Sum.inr j) ≠ x (TermV.pal 0) := by
      rw [← hcx (TermV.pal 0)]
      exact hprop (Sum.inr j) (Sum.inl (TermV.pal 0)) hj trivial
        ((graphA_adj_inr_inl_iff d A j (TermV.pal 0)).mpr (Or.inr (Or.inl rfl)))
    have hc2 : c (Sum.inr j) ≠ x (TermV.pal 2) := by
      rw [← hcx (TermV.pal 2)]
      exact hprop (Sum.inr j) (Sum.inl (TermV.pal 2)) hj trivial
        ((graphA_adj_inr_inl_iff d A j (TermV.pal 2)).mpr (Or.inr (Or.inr rfl)))
    have hc_eq : c (Sum.inr j) = x (TermV.pal 1) :=
      fin3_eq_of_ne_ne (x (TermV.pal 0)) (x (TermV.pal 2)) _ _ h02 hc0 hc2 h01.symm h12
    have hcf : c (Sum.inr j) ≠ x (TermV.flag j) := by
      rw [← hcx (TermV.flag j)]
      exact hprop (Sum.inr j) (Sum.inl (TermV.flag j)) hj trivial
        ((graphA_adj_inr_inl_iff d A j (TermV.flag j)).mpr (Or.inl rfl))
    have hf2 : x (TermV.flag j) ≠ x (TermV.pal 2) :=
      hpt (TermV.flag j) (TermV.pal 2) (Or.inr (Or.inl rfl))
    rw [hc_eq] at hcf
    exact fin3_eq_of_ne_ne (x (TermV.pal 1)) (x (TermV.pal 2)) _ _ h12 hcf.symm hf2 h01 h02
  · rintro ⟨hpt, hflag0⟩
    have hpal_inj := properTerm_pal_inj hpt
    have h10 : x (TermV.pal 1) ≠ x (TermV.pal 0) := fun h => by
      have := hpal_inj h
      exact absurd this (by decide)
    have h12 : x (TermV.pal 1) ≠ x (TermV.pal 2) := fun h => by
      have := hpal_inj h
      exact absurd this (by decide)
    refine ⟨Sum.elim x (fun _ => x (TermV.pal 1)), fun _ => rfl, ?_⟩
    intro v w hv hw hadj
    cases v with
    | inl a =>
      cases w with
      | inl b => exact hpt a b hadj
      | inr j =>
        have hadj' : (graphA d A).Adj (Sum.inr j) (Sum.inl a) := hadj.symm
        rw [graphA_adj_inr_inl_iff] at hadj'
        dsimp [Sum.elim]
        rcases hadj' with rfl | rfl | rfl
        · rw [hflag0 j hw]
          exact h10.symm
        · exact h10.symm
        · exact h12.symm
    | inr j =>
      cases w with
      | inl b =>
        rw [graphA_adj_inr_inl_iff] at hadj
        dsimp [Sum.elim]
        rcases hadj with rfl | rfl | rfl
        · rw [hflag0 j hv]
          exact h10
        · exact h10
        · exact h12
      | inr j' => exact False.elim (graphA_not_adj_inr_inr d A j j' hadj)

lemma main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (u m d : Nat) (A : Fin u → Fin m → Bool), u + 1 ≤ 3 ^ d →
      ∃ (k : Nat) (G : SimpleGraph (Fin k ⊕ Fin m)) (D : Finset (Fin k)),
        k ≤ d + 3 + m * (1 + 3 ^ d * (3 * d + 4)) ∧
        D.card ≤ d + 3 ∧
        (G.induce {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}).IsAcyclic ∧
        (∀ i j : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr j)) ∧
        (∀ j : Fin m, (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i))).card = 3) ∧
        let ext := fun (S : Finset (Fin m)) (x : Fin k → Fin 3) =>
          let keep : (Fin k ⊕ Fin m) → Prop := Sum.elim (fun _ => True) (fun j => j ∈ S)
          ∃ c : (Fin k ⊕ Fin m) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
            ∀ v w, keep v → keep w → G.Adj v w → c v ≠ c w
        (∃ x, ext Finset.univ x) ∧
        ∀ S T : Finset (Fin m),
          (∀ x, ext S x → ext T x) ↔
          ∀ i : Fin u, (∃ j ∈ T, A i j = true) → ∃ j ∈ S, A i j = true := by
  classical
  intro u m d A hu
  let k : Nat := Fintype.card (TermV d m)
  let e : TermV d m ≃ Fin k := Fintype.equivFin (TermV d m)
  let f : Fin k ⊕ Fin m ≃ TermV d m ⊕ Fin m := e.symm.sumCongr (Equiv.refl (Fin m))
  let G : SimpleGraph (Fin k ⊕ Fin m) := (graphA d A).comap f
  let D : Finset (Fin k) := (DTerm d m).map e.toEmbedding
  have hmemD : ∀ i : Fin k, i ∈ D ↔ e.symm i ∈ DTerm d m := by
    intro i
    simp only [D, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · intro h
      exact ⟨e.symm i, h, by simp⟩
  have hk : k ≤ d + 3 + m * (1 + 3 ^ d * (3 * d + 4)) := card_termV_le d m
  have hD : D.card ≤ d + 3 := by
    rw [Finset.card_map]
    exact card_DTerm_le d m
  have hAcyc : (G.induce {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}).IsAcyclic := by
    let S₁ : Set (Fin k ⊕ Fin m) := {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}
    let S₂ : Set (TermV d m ⊕ Fin m) := {v | Sum.elim (fun i => i ∉ DTerm d m) (fun _ => True) v}
    let gFun : S₁ → S₂ := fun v =>
      ⟨f v.val, by
        rcases v with ⟨i | j, hv⟩
        · simpa [S₁, S₂, f, hmemD] using hv
        · trivial⟩
    have hg_inj : Function.Injective gFun := by
      intro x y hxy
      apply Subtype.ext
      exact f.injective (congrArg Subtype.val hxy)
    let hom : G.induce S₁ →g (graphA d A).induce S₂ :=
      ⟨gFun, fun h => h⟩
    exact (graphA_induce_acyclic d A).comap hom hg_inj
  have hInd : ∀ i j : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr j) := fun i j =>
    graphA_not_adj_inr_inr d A i j
  have hDeg : ∀ j : Fin m,
      (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i))).card = 3 := by
    intro j
    have hset : Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i)) =
        ({e (TermV.flag j), e (TermV.pal 0), e (TermV.pal 2)} : Finset (Fin k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hadj : G.Adj (Sum.inr j) (Sum.inl i) ↔ (graphA d A).Adj (Sum.inr j) (Sum.inl (e.symm i)) :=
        Iff.rfl
      rw [hadj, graphA_adj_inr_inl_iff]
      constructor
      · rintro (h | h | h)
        · left; exact e.symm_apply_eq.mp h
        · right; left; exact e.symm_apply_eq.mp h
        · right; right; exact e.symm_apply_eq.mp h
      · rintro (rfl | rfl | rfl)
        · left; simp
        · right; left; simp
        · right; right; simp
    rw [hset]
    have h1 : e (TermV.flag j) ≠ e (TermV.pal 0) := fun h => by
      have := e.injective h; cases this
    have h2 : e (TermV.flag j) ≠ e (TermV.pal 2) := fun h => by
      have := e.injective h; cases this
    have h3 : e (TermV.pal 0) ≠ e (TermV.pal 2) := fun h => by
      have := e.injective h; cases this
    simp [h1, h2, h3]
  have hext_iff : ∀ (S : Finset (Fin m)) (x : Fin k → Fin 3),
      (let keep : (Fin k ⊕ Fin m) → Prop := Sum.elim (fun _ => True) (fun j => j ∈ S)
       ∃ c : (Fin k ⊕ Fin m) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
         ∀ v w, keep v → keep w → G.Adj v w → c v ≠ c w) ↔
      extA d A S (fun t => x (e t)) := by
    intro S x
    constructor
    · rintro ⟨c, hcx, hprop⟩
      refine ⟨fun v => c (f.symm v), ?_, ?_⟩
      · intro t
        dsimp [f]
        exact hcx (e t)
      · intro v w hv hw hadj
        have hv' : Sum.elim (fun _ => True) (fun j => j ∈ S) (f.symm v) := by
          cases v with
          | inl _ => trivial
          | inr _ => exact hv
        have hw' : Sum.elim (fun _ => True) (fun j => j ∈ S) (f.symm w) := by
          cases w with
          | inl _ => trivial
          | inr _ => exact hw
        have hadj' : G.Adj (f.symm v) (f.symm w) := by
          change (graphA d A).Adj (f (f.symm v)) (f (f.symm w))
          simpa using hadj
        exact hprop _ _ hv' hw' hadj'
    · rintro ⟨c, hcx, hprop⟩
      refine ⟨fun v => c (f v), ?_, ?_⟩
      · intro i
        simp [f, hcx]
      · intro v w hv hw hadj
        have hv' : Sum.elim (fun _ => True) (fun j => j ∈ S) (f v) := by
          cases v with
          | inl _ => trivial
          | inr _ => exact hv
        have hw' : Sum.elim (fun _ => True) (fun j => j ∈ S) (f w) := by
          cases w with
          | inl _ => trivial
          | inr _ => exact hw
        exact hprop _ _ hv' hw' hadj
  refine ⟨k, G, D, hk, hD, hAcyc, hInd, hDeg, ?_, ?_⟩
  · let c_spare : Fin (3 ^ d) := ⟨u, by omega⟩
    obtain ⟨xA, hxA_prop, hxA_pal, _, hxA_flag⟩ := exists_properTerm_of_code d A c_spare
    refine ⟨fun i => xA (e.symm i), ?_⟩
    dsimp only
    rw [hext_iff]
    have hxeq : (fun t => xA (e.symm (e t))) = xA := by
      funext t
      simp
    rw [hxeq, extA_iff_proper_and_false]
    refine ⟨hxA_prop, ?_⟩
    intro j _
    rw [hxA_flag j, hxA_pal 0, targetBit_of_not_lt d A c_spare (Nat.lt_irrefl u) j]
    rfl
  · intro S T
    constructor
    · intro hST i ⟨jT, hjT, hAjT⟩
      by_contra hnoS
      push Not at hnoS
      let ci : Fin (3 ^ d) := ⟨i.val, by have := i.isLt; omega⟩
      obtain ⟨xA, hxA_prop, hxA_pal, _, hxA_flag⟩ := exists_properTerm_of_code d A ci
      let x : Fin k → Fin 3 := fun idx => xA (e.symm idx)
      have hxeq : (fun t => x (e t)) = xA := by
        funext t
        simp [x]
      have htb : ∀ j : Fin m, targetBit d A ci j = A i j := fun j =>
        targetBit_of_lt d A ci i.isLt j
      have hxS : extA d A S xA := by
        rw [extA_iff_proper_and_false]
        refine ⟨hxA_prop, ?_⟩
        intro j hj
        rw [hxA_flag j, hxA_pal 0, htb j]
        have hfalse : A i j = false := Bool.eq_false_iff.mpr (hnoS j hj)
        rw [hfalse]
        rfl
      have hxS' := (hext_iff S x).mpr (by rw [hxeq]; exact hxS)
      have hxT' := hST x hxS'
      have hxT : extA d A T xA := by
        have := (hext_iff T x).mp hxT'
        rwa [hxeq] at this
      rw [extA_iff_proper_and_false] at hxT
      have hflagT := hxT.2 jT hjT
      rw [hxA_flag jT, hxA_pal 0, htb jT, hAjT] at hflagT
      exact absurd hflagT (by decide)
    · intro hcov x hxS'
      dsimp only at hxS' ⊢
      rw [hext_iff] at hxS' ⊢
      let xA : TermV d m → Fin 3 := fun t => x (e t)
      change extA d A S xA at hxS'
      change extA d A T xA
      rw [extA_iff_proper_and_false] at hxS' ⊢
      obtain ⟨hpt, hflagS⟩ := hxS'
      refine ⟨hpt, ?_⟩
      have hpal_inj := properTerm_pal_inj hpt
      let π : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective (fun γ => xA (TermV.pal γ)) (Finite.injective_iff_bijective.mp hpal_inj)
      let y : TermV d m → Fin 3 := fun t => π.symm (xA t)
      have hy_prop : ProperTerm d A y := fun a b hab => by
        intro heq
        exact hpt a b hab (π.symm.injective heq)
      have hy_pal : ∀ γ : Fin 3, y (TermV.pal γ) = γ := fun γ => by
        dsimp [y]
        exact π.symm_apply_apply γ
      let c := encode d (fun r => y (TermV.sel r))
      have hy_flag : ∀ j : Fin m, y (TermV.flag j) = goodColor (targetBit d A c j) := fun j =>
        normalized_sound hy_prop hy_pal j
      intro jT hjT
      have hflagT_false : targetBit d A c jT = false := by
        by_cases hc : c.val < u
        · let i : Fin u := ⟨c.val, hc⟩
          have htb : ∀ j : Fin m, targetBit d A c j = A i j := fun j =>
            targetBit_of_lt d A c hc j
          rw [htb jT]
          by_contra hne
          have htrue : A i jT = true := Bool.eq_true_of_not_eq_false hne
          obtain ⟨jS, hjS, hAjS⟩ := hcov i ⟨jT, hjT, htrue⟩
          have hS0 : y (TermV.flag jS) = 0 := by
            dsimp [y]
            rw [hflagS jS hjS]
            exact π.symm_apply_apply 0
          rw [hy_flag jS, htb jS, hAjS] at hS0
          exact absurd hS0 (by decide)
        · exact targetBit_of_not_lt d A c hc jT
      have hyT : y (TermV.flag jT) = 0 := by
        rw [hy_flag jT, hflagT_false]
        rfl
      have h1 : xA (TermV.flag jT) = π 0 := by
        rw [← hyT]
        dsimp [y]
        exact (π.apply_symm_apply _).symm
      exact h1

end PEqualNP.Outside.L_pcx_492_aux

theorem PEqualNP.Outside.L_pcx_492 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (u m d : Nat) (A : Fin u → Fin m → Bool), u + 1 ≤ 3 ^ d →
  ∃ (k : Nat) (G : SimpleGraph (Fin k ⊕ Fin m)) (D : Finset (Fin k)),
    k ≤ d + 3 + m * (1 + 3 ^ d * (3 * d + 4)) ∧
    D.card ≤ d + 3 ∧
    (G.induce {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}).IsAcyclic ∧
    (∀ i j : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr j)) ∧
    (∀ j : Fin m, (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i))).card = 3) ∧
    let ext := fun (S : Finset (Fin m)) (x : Fin k → Fin 3) =>
      let keep : (Fin k ⊕ Fin m) → Prop := Sum.elim (fun _ => True) (fun j => j ∈ S)
      ∃ c : (Fin k ⊕ Fin m) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ v w, keep v → keep w → G.Adj v w → c v ≠ c w
    (∃ x, ext Finset.univ x) ∧
    ∀ S T : Finset (Fin m),
      (∀ x, ext S x → ext T x) ↔
      ∀ i : Fin u, (∃ j ∈ T, A i j = true) → ∃ j ∈ S, A i j = true) := by
  exact PEqualNP.Outside.L_pcx_492_aux.main
