import FiniteGeometry.AsymmetricCover

namespace FiniteGeometry.AsymmetricCover

/-- Transport a cover from any 7-element finset to `Finset.univ : Finset (Fin 7)`. -/
theorem covers_fin7_of_card_eq {ι : Type*} [DecidableEq ι]
    {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card = 7) (hC : Covers A C) :
    ∃ C' : Finset (Finset (Fin 7)), Covers Finset.univ C' ∧ C'.card = C.card := by
  classical
  let e : ↥A ≃ Fin 7 := Finset.equivFinOfCardEq hA
  let g : Fin 7 → ι := fun i => (e.symm i).1
  have hgInj : Function.Injective g := fun i j hij => e.symm.injective (Subtype.ext hij)
  let f : Finset ι → Finset (Fin 7) := fun s => Finset.univ.filter (fun i : Fin 7 => g i ∈ s)
  have hfImg : ∀ s : Finset ι, s ⊆ A → (f s).image g = s := by
    intro s hs
    ext a
    simp only [Finset.mem_image, f, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro ha
      refine ⟨e ⟨a, hs ha⟩, ?_, ?_⟩
      · simpa [g] using ha
      · simp [g]
  have hfCard : ∀ s : Finset ι, s ⊆ A → (f s).card = s.card := by
    intro s hs
    have h := Finset.card_image_of_injective (f s) hgInj
    rw [hfImg s hs] at h
    exact h.symm
  refine ⟨C.image f, ?_, ?_⟩
  · constructor
    · intro c _
      exact Finset.subset_univ c
    · intro x _
      let y : Finset ι := x.image g
      have hyA : y ⊆ A := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        exact (e.symm i).2
      obtain ⟨c, hc, hyc, hcard⟩ := hC.2 y hyA
      refine ⟨f c, Finset.mem_image_of_mem f hc, ?_, ?_⟩
      · intro i hi
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hyc (Finset.mem_image_of_mem g hi)
      · rw [hfCard c (hC.1 c hc)]
        have hyCard : y.card = x.card := Finset.card_image_of_injective x hgInj
        omega
  · apply Finset.card_image_of_injOn
    intro c1 hc1 c2 hc2 heq
    rw [← hfImg c1 (hC.1 c1 hc1), ← hfImg c2 (hC.1 c2 hc2), heq]

end FiniteGeometry.AsymmetricCover
