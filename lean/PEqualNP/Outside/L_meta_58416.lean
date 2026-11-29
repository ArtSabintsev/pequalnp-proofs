import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58416 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115518 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [17, 18]⟩], 19⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
