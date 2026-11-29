import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279105341 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
