import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58382 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50857 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [13, 18]⟩], 19⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
