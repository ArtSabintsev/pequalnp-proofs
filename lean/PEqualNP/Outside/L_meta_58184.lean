import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58184 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507707 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
