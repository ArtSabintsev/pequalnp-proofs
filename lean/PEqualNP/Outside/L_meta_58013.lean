import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58013 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198201 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
