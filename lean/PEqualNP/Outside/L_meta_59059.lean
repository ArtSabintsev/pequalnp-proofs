import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59059 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860476 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [10, 19]⟩], 20⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
