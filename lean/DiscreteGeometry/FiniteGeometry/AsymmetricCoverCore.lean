import FiniteGeometry.AsymmetricCover

namespace FiniteGeometry.AsymmetricCover

open scoped BigOperators

def IsProfile (C : Finset (Finset (Fin 7))) (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Prop :=
  layer C 0 = a0 ∧ layer C 1 = a1 ∧ layer C 2 = a2 ∧
  layer C 3 = a3 ∧ layer C 4 = a4 ∧ layer C 5 = a5 ∧ layer C 6 = a6

theorem layer_le_choose (C : Finset (Finset (Fin 7))) (i : ℕ) :
    layer C i ≤ (7 : ℕ).choose i := by
  unfold layer
  have hsub : C.filter (fun c => c.card = i) ⊆ (Finset.univ : Finset (Fin 7)).powersetCard i := by
    intro c hc
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ c, (Finset.mem_filter.mp hc).2⟩
  calc
    (C.filter (fun c => c.card = i)).card
        ≤ ((Finset.univ : Finset (Fin 7)).powersetCard i).card := Finset.card_le_card hsub
    _ = (7 : ℕ).choose i := by simp [Finset.card_powersetCard]

private theorem card_six_eq_erase {c : Finset (Fin 7)} (hc : c.card = 6) :
    ∃ i : Fin 7, c = Finset.univ.erase i := by
  have hcomp : (Finset.univ \ c).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ c), Finset.card_univ, Fintype.card_fin, hc]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcomp
  refine ⟨i, ?_⟩
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hxc hxi
    subst hxi
    have hx : x ∈ Finset.univ \ c := by rw [hi]; exact Finset.mem_singleton_self x
    exact (Finset.mem_sdiff.mp hx).2 hxc
  · intro hxi
    by_contra hxc
    have hx : x ∈ Finset.univ \ c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxc⟩
    rw [hi] at hx
    exact hxi (Finset.mem_singleton.mp hx)

theorem weight6_overlap_ineq {C : Finset (Finset (Fin 7))} (hC : Covers Finset.univ C) :
    (7 - layer C 6).choose 3 ≤ 5 * layer C 5 + layer C 4 := by
  classical
  by_cases h6 : 4 < layer C 6
  · rw [Nat.choose_eq_zero_of_lt (by omega : 7 - layer C 6 < 3)]
    exact Nat.zero_le _
  · have h6 : layer C 6 ≤ 4 := Nat.le_of_not_lt h6
    let P6 : Finset (Fin 7) := Finset.univ.filter fun i => Finset.univ.erase i ∈ C
    let M : Finset (Fin 7) := Finset.univ \ P6
    have heraseInj : Function.Injective (fun i : Fin 7 => (Finset.univ : Finset (Fin 7)).erase i) := by
      intro i j hij
      by_contra hne
      have hi : i ∈ (Finset.univ : Finset (Fin 7)).erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      dsimp only at hij
      rw [← hij] at hi
      exact (Finset.mem_erase.mp hi).1 rfl
    have hP6Card : P6.card = layer C 6 := by
      unfold layer
      have heq : C.filter (fun c => c.card = 6) = P6.image (fun i : Fin 7 => Finset.univ.erase i) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_image, P6, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hc, hcard⟩
          obtain ⟨i, hce⟩ := card_six_eq_erase hcard
          refine ⟨i, ?_, hce.symm⟩
          rw [← hce]
          exact hc
        · rintro ⟨i, hi, rfl⟩
          refine ⟨hi, ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [heq, Finset.card_image_of_injective _ heraseInj]
    have hMCard : M.card = 7 - layer C 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P6), Finset.card_univ, Fintype.card_fin, hP6Card]
    let T : Finset (Finset (Fin 7)) := (M.powersetCard (4 - layer C 6)).image (fun y => P6 ∪ y)
    have hDisjM : ∀ y ∈ M.powersetCard (4 - layer C 6), Disjoint P6 y := by
      intro y hy
      rw [Finset.disjoint_left]
      intro i hiP hiy
      have hiM : i ∈ M := (Finset.mem_powersetCard.mp hy).1 hiy
      exact (Finset.mem_sdiff.mp hiM).2 hiP
    have hTInj : Set.InjOn (fun y => P6 ∪ y) ↑(M.powersetCard (4 - layer C 6)) := by
      intro y1 hy1 y2 hy2 heq
      have hd1 := hDisjM y1 hy1
      have hd2 := hDisjM y2 hy2
      dsimp only at heq
      ext x
      constructor
      · intro hx1
        have hx : x ∈ P6 ∪ y1 := Finset.mem_union_right P6 hx1
        rw [heq] at hx
        rcases Finset.mem_union.mp hx with hxP | hx2
        · exact False.elim (Finset.disjoint_left.mp hd1 hxP hx1)
        · exact hx2
      · intro hx2
        have hx : x ∈ P6 ∪ y2 := Finset.mem_union_right P6 hx2
        rw [← heq] at hx
        rcases Finset.mem_union.mp hx with hxP | hx1
        · exact False.elim (Finset.disjoint_left.mp hd2 hxP hx2)
        · exact hx1
    have hTCard : T.card = (7 - layer C 6).choose 3 := by
      rw [Finset.card_image_of_injOn hTInj, Finset.card_powersetCard, hMCard]
      rw [← Nat.choose_symm (by omega : 4 - layer C 6 ≤ 7 - layer C 6)]
      congr 1
      omega
    let C45 : Finset (Finset (Fin 7)) := C.filter (fun c => c.card = 4 ∨ c.card = 5)
    have hSub : T ⊆ C45.biUnion (fun c => c.powersetCard 4) := by
      intro x hxT
      rcases Finset.mem_image.mp hxT with ⟨y, hy, rfl⟩
      have hd := hDisjM y hy
      have hyCard : y.card = 4 - layer C 6 := (Finset.mem_powersetCard.mp hy).2
      have hxCard : (P6 ∪ y).card = 4 := by
        rw [Finset.card_union_of_disjoint hd, hP6Card, hyCard]
        omega
      obtain ⟨c, hc, hxc, hcc⟩ := hC.2 (P6 ∪ y) (Finset.subset_univ _)
      have hcLo : 4 ≤ c.card := by
        have := Finset.card_le_card hxc
        omega
      have hcHi : c.card ≤ 6 := by omega
      have hcNe6 : c.card ≠ 6 := by
        intro hc6
        obtain ⟨i, hce⟩ := card_six_eq_erase hc6
        have hiP6 : i ∈ P6 := by
          simp only [P6, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hce]
          exact hc
        have hiC : i ∈ c := hxc (Finset.mem_union_left y hiP6)
        rw [hce] at hiC
        exact (Finset.mem_erase.mp hiC).1 rfl
      have hc45 : c ∈ C45 := Finset.mem_filter.mpr ⟨hc, by omega⟩
      exact Finset.mem_biUnion.mpr ⟨c, hc45, Finset.mem_powersetCard.mpr ⟨hxc, hxCard⟩⟩
    have hBound : T.card ≤ ∑ c ∈ C45, (c.powersetCard 4).card :=
      (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    have hSum : ∑ c ∈ C45, (c.powersetCard 4).card = 5 * layer C 5 + layer C 4 := by
      have hDisj45 : Disjoint (C.filter (fun c => c.card = 5)) (C.filter (fun c => c.card = 4)) := by
        rw [Finset.disjoint_left]
        intro c h5 h4
        have e5 := (Finset.mem_filter.mp h5).2
        have e4 := (Finset.mem_filter.mp h4).2
        omega
      have hUnion : C45 = C.filter (fun c => c.card = 5) ∪ C.filter (fun c => c.card = 4) := by
        ext c
        simp only [C45, Finset.mem_filter, Finset.mem_union]
        tauto
      rw [hUnion, Finset.sum_union hDisj45]
      have s5 : ∑ c ∈ C.filter (fun c => c.card = 5), (c.powersetCard 4).card = 5 * layer C 5 := by
        have hcongr : ∑ c ∈ C.filter (fun c => c.card = 5), (c.powersetCard 4).card =
            ∑ _c ∈ C.filter (fun c => c.card = 5), 5 := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.card_powersetCard, (Finset.mem_filter.mp hc).2]
          decide
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
        rfl
      have s4 : ∑ c ∈ C.filter (fun c => c.card = 4), (c.powersetCard 4).card = layer C 4 := by
        have hcongr : ∑ c ∈ C.filter (fun c => c.card = 4), (c.powersetCard 4).card =
            ∑ _c ∈ C.filter (fun c => c.card = 4), 1 := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.card_powersetCard, (Finset.mem_filter.mp hc).2]
          decide
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
        rfl
      rw [s5, s4]
    rw [hTCard, hSum] at hBound
    exact hBound

set_option maxHeartbeats 0 in
theorem classify_profile_arith (a0 a1 a2 a3 a4 a5 a6 : ℕ)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 + a6 = 12)
    (hb0 : a0 ≤ 1) (hb1 : a1 ≤ 7) (hb2 : a2 ≤ 21) (hb3 : a3 ≤ 35)
    (hb4 : a4 ≤ 35) (hb5 : a5 ≤ 21) (hb6 : a6 ≤ 7)
    (hr0 : 1 ≤ a0 + a1 + a2)
    (hr1 : 7 ≤ a1 + 2 * a2 + 3 * a3)
    (hr2 : 21 ≤ a2 + 3 * a3 + 6 * a4)
    (hr3 : 35 ≤ a3 + 4 * a4 + 10 * a5)
    (hr4 : 35 ≤ a4 + 5 * a5 + 15 * a6)
    (hp1 : 49 ≤ a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6)
    (hp2 : 84 ≤ a2 + 3 * a3 + 6 * a4 + 10 * a5 + 15 * a6)
    (hp3 : 70 ≤ a3 + 4 * a4 + 10 * a5 + 20 * a6)
    (hp4 : 35 ≤ a4 + 5 * a5 + 15 * a6)
    (hw6 : (7 - a6).choose 3 ≤ 5 * a5 + a4) :
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 3 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 4 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 5 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 4 ∧ a5 = 2 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 4 ∧ a5 = 3 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 4 ∧ a5 = 4 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 5 ∧ a5 = 2 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 3 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 4 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 5 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 3 ∧ a5 = 2 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 3 ∧ a5 = 3 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 4 ∧ a5 = 2 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 4 ∧ a4 = 2 ∧ a5 = 3 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 3 ∧ a5 = 3 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 3 ∧ a5 = 4 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 3 ∧ a5 = 5 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 4 ∧ a5 = 2 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 4 ∧ a5 = 3 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 4 ∧ a5 = 4 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 5 ∧ a5 = 2 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 3 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 3 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 4 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 2 ∧ a4 = 3 ∧ a5 = 5 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 2 ∧ a4 = 4 ∧ a5 = 2 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 2 ∧ a4 = 4 ∧ a5 = 3 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 2 ∧ a4 = 4 ∧ a5 = 4 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 2 ∧ a4 = 5 ∧ a5 = 2 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 3 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 4 ∧ a6 = 2)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 5 ∧ a6 = 1)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 3 ∧ a5 = 2 ∧ a6 = 3)
      ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 3 ∧ a5 = 3 ∧ a6 = 2)
      ∨ (a0 = 1 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 3 ∧ a6 = 3)
      ∨ (a0 = 1 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 4 ∧ a6 = 2)
      ∨ (a0 = 1 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 3 ∧ a5 = 2 ∧ a6 = 3) := by
  rcases (by omega : a6 = 0 ∨ a6 = 1 ∨ a6 = 2 ∨ a6 = 3 ∨ a6 = 4 ∨ a6 = 5 ∨ a6 = 6 ∨ a6 = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw6' : 35 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 0).choose 3 = 35 from by decide] using hw6
    omega
  · have hw6' : 20 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 1).choose 3 = 20 from by decide] using hw6
    rcases (by omega : a0 = 0) with rfl
    rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl
    · rcases (by omega : a2 = 1 ∨ a2 = 2) with rfl | rfl
      · rcases (by omega : a3 = 2 ∨ a3 = 3) with rfl | rfl
        · rcases (by omega : a4 = 3 ∨ a4 = 4) with rfl | rfl
          · rcases (by omega : a5 = 5) with rfl
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          · rcases (by omega : a5 = 4) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))
        · rcases (by omega : a4 = 2) with rfl
          rcases (by omega : a5 = 5) with rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))
      · rcases (by omega : a3 = 1) with rfl
        rcases (by omega : a4 = 3 ∨ a4 = 4) with rfl | rfl
        · rcases (by omega : a5 = 5) with rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))
        · rcases (by omega : a5 = 4) with rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))
    · rcases (by omega : a2 = 0) with rfl
      rcases (by omega : a3 = 2 ∨ a3 = 3) with rfl | rfl
      · rcases (by omega : a4 = 3 ∨ a4 = 4) with rfl | rfl
        · rcases (by omega : a5 = 5) with rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))))
        · rcases (by omega : a5 = 4) with rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))))))))
      · rcases (by omega : a4 = 2) with rfl
        rcases (by omega : a5 = 5) with rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))))))))))))
  · have hw6' : 10 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 2).choose 3 = 10 from by decide] using hw6
    rcases (by omega : a0 = 0 ∨ a0 = 1) with rfl | rfl
    · rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl
      · rcases (by omega : a2 = 1 ∨ a2 = 2) with rfl | rfl
        · rcases (by omega : a3 = 2 ∨ a3 = 3 ∨ a3 = 4) with rfl | rfl | rfl
          · rcases (by omega : a4 = 3 ∨ a4 = 4 ∨ a4 = 5) with rfl | rfl | rfl
            · rcases (by omega : a5 = 4) with rfl
              exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            · rcases (by omega : a5 = 3) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))
            · rcases (by omega : a5 = 2) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))
          · rcases (by omega : a4 = 2 ∨ a4 = 3 ∨ a4 = 4) with rfl | rfl | rfl
            · rcases (by omega : a5 = 4) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))
            · rcases (by omega : a5 = 3) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))
            · rcases (by omega : a5 = 2) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))
          · rcases (by omega : a4 = 2) with rfl
            rcases (by omega : a5 = 3) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))
        · rcases (by omega : a3 = 1 ∨ a3 = 2) with rfl | rfl
          · rcases (by omega : a4 = 3 ∨ a4 = 4 ∨ a4 = 5) with rfl | rfl | rfl
            · rcases (by omega : a5 = 4) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))
            · rcases (by omega : a5 = 3) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))
            · rcases (by omega : a5 = 2) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))
          · rcases (by omega : a4 = 3) with rfl
            rcases (by omega : a5 = 3) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))
      · rcases (by omega : a2 = 0) with rfl
        rcases (by omega : a3 = 2 ∨ a3 = 3) with rfl | rfl
        · rcases (by omega : a4 = 3 ∨ a4 = 4 ∨ a4 = 5) with rfl | rfl | rfl
          · rcases (by omega : a5 = 4) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))))
          · rcases (by omega : a5 = 3) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))))))
          · rcases (by omega : a5 = 2) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))))))))
        · rcases (by omega : a4 = 2 ∨ a4 = 3) with rfl | rfl
          · rcases (by omega : a5 = 4) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))))))))))
          · rcases (by omega : a5 = 3) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))))))))))))))
    · rcases (by omega : a1 = 0) with rfl
      rcases (by omega : a2 = 0) with rfl
      rcases (by omega : a3 = 3) with rfl
      rcases (by omega : a4 = 2) with rfl
      rcases (by omega : a5 = 4) with rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))))))))))))))))
  · have hw6' : 4 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 3).choose 3 = 4 from by decide] using hw6
    rcases (by omega : a0 = 0 ∨ a0 = 1) with rfl | rfl
    · rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl
      · rcases (by omega : a2 = 1 ∨ a2 = 2) with rfl | rfl
        · rcases (by omega : a3 = 2 ∨ a3 = 3) with rfl | rfl
          · rcases (by omega : a4 = 3 ∨ a4 = 4) with rfl | rfl
            · rcases (by omega : a5 = 3) with rfl
              exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rcases (by omega : a5 = 2) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
          · rcases (by omega : a4 = 2 ∨ a4 = 3) with rfl | rfl
            · rcases (by omega : a5 = 3) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))
            · rcases (by omega : a5 = 2) with rfl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))
        · rcases (by omega : a3 = 1) with rfl
          rcases (by omega : a4 = 3 ∨ a4 = 4) with rfl | rfl
          · rcases (by omega : a5 = 3) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))
          · rcases (by omega : a5 = 2) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))
      · rcases (by omega : a2 = 0) with rfl
        rcases (by omega : a3 = 2 ∨ a3 = 3) with rfl | rfl
        · rcases (by omega : a4 = 3 ∨ a4 = 4) with rfl | rfl
          · rcases (by omega : a5 = 3) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))
          · rcases (by omega : a5 = 2) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))))))
        · rcases (by omega : a4 = 2 ∨ a4 = 3) with rfl | rfl
          · rcases (by omega : a5 = 3) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))))))))))))))))))))))
          · rcases (by omega : a5 = 2) with rfl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))))))))))))
    · rcases (by omega : a1 = 0) with rfl
      rcases (by omega : a2 = 0) with rfl
      rcases (by omega : a3 = 3) with rfl
      rcases (by omega : a4 = 2 ∨ a4 = 3) with rfl | rfl
      · rcases (by omega : a5 = 3) with rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))))))))))))))
      · rcases (by omega : a5 = 2) with rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))))))))))))))))))))))
  · have hw6' : 1 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 4).choose 3 = 1 from by decide] using hw6
    omega
  · have hw6' : 0 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 5).choose 3 = 0 from by decide] using hw6
    omega
  · have hw6' : 0 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 6).choose 3 = 0 from by decide] using hw6
    omega
  · have hw6' : 0 ≤ 5 * a5 + a4 := by
      simpa only [show (7 - 7).choose 3 = 0 from by decide] using hw6
    omega

set_option maxHeartbeats 0 in
theorem classify_profile_fin7 {C : Finset (Finset (Fin 7))}
    (hC : Covers Finset.univ C) (hlt : C.card < 14) :
    C.card = 13 ∧ layer C 7 = 1 ∧
      (IsProfile C 0 0 1 2 3 3 3
       ∨ IsProfile C 0 0 1 2 3 4 2
       ∨ IsProfile C 0 0 1 2 3 5 1
       ∨ IsProfile C 0 0 1 2 4 2 3
       ∨ IsProfile C 0 0 1 2 4 3 2
       ∨ IsProfile C 0 0 1 2 4 4 1
       ∨ IsProfile C 0 0 1 2 5 2 2
       ∨ IsProfile C 0 0 1 3 2 3 3
       ∨ IsProfile C 0 0 1 3 2 4 2
       ∨ IsProfile C 0 0 1 3 2 5 1
       ∨ IsProfile C 0 0 1 3 3 2 3
       ∨ IsProfile C 0 0 1 3 3 3 2
       ∨ IsProfile C 0 0 1 3 4 2 2
       ∨ IsProfile C 0 0 1 4 2 3 2
       ∨ IsProfile C 0 0 2 1 3 3 3
       ∨ IsProfile C 0 0 2 1 3 4 2
       ∨ IsProfile C 0 0 2 1 3 5 1
       ∨ IsProfile C 0 0 2 1 4 2 3
       ∨ IsProfile C 0 0 2 1 4 3 2
       ∨ IsProfile C 0 0 2 1 4 4 1
       ∨ IsProfile C 0 0 2 1 5 2 2
       ∨ IsProfile C 0 0 2 2 3 3 2
       ∨ IsProfile C 0 1 0 2 3 3 3
       ∨ IsProfile C 0 1 0 2 3 4 2
       ∨ IsProfile C 0 1 0 2 3 5 1
       ∨ IsProfile C 0 1 0 2 4 2 3
       ∨ IsProfile C 0 1 0 2 4 3 2
       ∨ IsProfile C 0 1 0 2 4 4 1
       ∨ IsProfile C 0 1 0 2 5 2 2
       ∨ IsProfile C 0 1 0 3 2 3 3
       ∨ IsProfile C 0 1 0 3 2 4 2
       ∨ IsProfile C 0 1 0 3 2 5 1
       ∨ IsProfile C 0 1 0 3 3 2 3
       ∨ IsProfile C 0 1 0 3 3 3 2
       ∨ IsProfile C 1 0 0 3 2 3 3
       ∨ IsProfile C 1 0 0 3 2 4 2
       ∨ IsProfile C 1 0 0 3 3 2 3) := by
  have hA : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  have hge : 13 ≤ C.card := lower7_profile hA hC
  have hcard : C.card = 13 := by omega
  have ht := top_layer hC
  rw [hA] at ht
  have hs := sum_layer_card hC
  have hr0 := rank_profile hC 0
  have hr1 := rank_profile hC 1
  have hr2 := rank_profile hC 2
  have hr3 := rank_profile hC 3
  have hr4 := rank_profile hC 4
  have hp1 := puncture_profile hC 1 8 (fun J hJ D hD => lower6_profile (C := D) (A := Finset.univ \ J) (by
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hsub, hA, hc]) hD)
  have hp2 := puncture_profile hC 2 5 (fun J hJ D hD => lower5_profile (C := D) (A := Finset.univ \ J) (by
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hsub, hA, hc]) hD)
  have hp3 := puncture_profile hC 3 3 (fun J hJ D hD => lower4_profile (C := D) (A := Finset.univ \ J) (by
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hsub, hA, hc]) hD)
  have hp4 := puncture_profile hC 4 2 (fun J hJ D hD => lower3_profile (C := D) (A := Finset.univ \ J) (by
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.card_sdiff_of_subset hsub, hA, hc]) hD)
  norm_num [hA, Finset.sum_range_succ, Nat.choose] at hs hr0 hr1 hr2 hr3 hr4 hp1 hp2 hp3 hp4
  have hb0 : layer C 0 ≤ 1 := (layer_le_choose C 0).trans (by decide)
  have hb1 : layer C 1 ≤ 7 := (layer_le_choose C 1).trans (by decide)
  have hb2 : layer C 2 ≤ 21 := (layer_le_choose C 2).trans (by decide)
  have hb3 : layer C 3 ≤ 35 := (layer_le_choose C 3).trans (by decide)
  have hb4 : layer C 4 ≤ 35 := (layer_le_choose C 4).trans (by decide)
  have hb5 : layer C 5 ≤ 21 := (layer_le_choose C 5).trans (by decide)
  have hb6 : layer C 6 ≤ 7 := (layer_le_choose C 6).trans (by decide)
  have hw6 := weight6_overlap_ineq hC
  refine ⟨hcard, ht, ?_⟩
  exact classify_profile_arith
    (layer C 0) (layer C 1) (layer C 2) (layer C 3) (layer C 4) (layer C 5) (layer C 6)
    (by omega) hb0 hb1 hb2 hb3 hb4 hb5 hb6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hw6

-- Step 2: CNF-to-Finset bridge (pure Prop variables, 7-bit supports, sequential counters).

def codeVar (C : Finset (Finset (Fin 7))) (word : ℕ) : Prop :=
  support 7 word ∈ C

def wordOf (x : Finset (Fin 7)) : ℕ :=
  (if (0 : Fin 7) ∈ x then 1 else 0) + 2 *
  ((if (1 : Fin 7) ∈ x then 1 else 0) + 2 *
  ((if (2 : Fin 7) ∈ x then 1 else 0) + 2 *
  ((if (3 : Fin 7) ∈ x then 1 else 0) + 2 *
  ((if (4 : Fin 7) ∈ x then 1 else 0) + 2 *
  ((if (5 : Fin 7) ∈ x then 1 else 0) + 2 *
   (if (6 : Fin 7) ∈ x then 1 else 0))))))

private theorem testBit_zero_add_two_mul {a b : ℕ} (ha : a ≤ 1) :
    (a + 2 * b).testBit 0 = decide (a = 1) := by
  match a with
  | 0 => simp [Nat.testBit_zero]
  | 1 => simp [Nat.testBit_zero]
  | _ + 2 => omega

private theorem testBit_succ_add_two_mul {a b k : ℕ} (ha : a ≤ 1) :
    (a + 2 * b).testBit (k + 1) = b.testBit k := by
  have hdiv : (a + 2 * b) / 2 = b := by omega
  simp [Nat.testBit_succ, hdiv]

private theorem testBit_wordOf_eq (x : Finset (Fin 7)) (i : Fin 7) :
    (wordOf x).testBit i.val = decide (i ∈ x) := by
  have b0 : (if (0 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b1 : (if (1 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b2 : (if (2 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b3 : (if (3 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b4 : (if (4 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b5 : (if (5 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  unfold wordOf
  fin_cases i
  · rw [testBit_zero_add_two_mul b0]; by_cases h : (0 : Fin 7) ∈ x <;> simp [h]
  · change Nat.testBit _ (0 + 1) = _
    rw [testBit_succ_add_two_mul b0, testBit_zero_add_two_mul b1]; by_cases h : (1 : Fin 7) ∈ x <;> simp [h]
  · change Nat.testBit _ (1 + 1) = _
    rw [testBit_succ_add_two_mul b0, testBit_succ_add_two_mul b1, testBit_zero_add_two_mul b2]
    by_cases h : (2 : Fin 7) ∈ x <;> simp [h]
  · change Nat.testBit _ (2 + 1) = _
    rw [testBit_succ_add_two_mul b0, testBit_succ_add_two_mul b1, testBit_succ_add_two_mul b2,
        testBit_zero_add_two_mul b3]
    by_cases h : (3 : Fin 7) ∈ x <;> simp [h]
  · change Nat.testBit _ (3 + 1) = _
    rw [testBit_succ_add_two_mul b0, testBit_succ_add_two_mul b1, testBit_succ_add_two_mul b2,
        testBit_succ_add_two_mul b3, testBit_zero_add_two_mul b4]
    by_cases h : (4 : Fin 7) ∈ x <;> simp [h]
  · change Nat.testBit _ (4 + 1) = _
    rw [testBit_succ_add_two_mul b0, testBit_succ_add_two_mul b1, testBit_succ_add_two_mul b2,
        testBit_succ_add_two_mul b3, testBit_succ_add_two_mul b4, testBit_zero_add_two_mul b5]
    by_cases h : (5 : Fin 7) ∈ x <;> simp [h]
  · change Nat.testBit _ (5 + 1) = _
    rw [testBit_succ_add_two_mul b0, testBit_succ_add_two_mul b1, testBit_succ_add_two_mul b2,
        testBit_succ_add_two_mul b3, testBit_succ_add_two_mul b4, testBit_succ_add_two_mul b5]
    by_cases h : (6 : Fin 7) ∈ x <;> simp [h, Nat.testBit_zero]

theorem wordOf_lt (x : Finset (Fin 7)) : wordOf x < 128 := by
  unfold wordOf
  have b0 : (if (0 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b1 : (if (1 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b2 : (if (2 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b3 : (if (3 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b4 : (if (4 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b5 : (if (5 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b6 : (if (6 : Fin 7) ∈ x then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

theorem support_wordOf (x : Finset (Fin 7)) : support 7 (wordOf x) = x := by
  ext i
  simp [support, testBit_wordOf_eq]

private theorem testBit_false_of_lt {n k : ℕ} (h : n < 2 ^ k) : n.testBit k = false := by
  have hd : n / 2 ^ k = 0 := Nat.div_eq_of_lt h
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]

theorem support7_injective_on {w1 w2 : ℕ} (h1 : w1 < 128) (h2 : w2 < 128)
    (heq : support 7 w1 = support 7 w2) : w1 = w2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have hmem := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hb1 : w1.testBit k <;> cases hb2 : w2.testBit k <;> simp_all
  · have hp : 128 ≤ 2 ^ k := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [testBit_false_of_lt (lt_of_lt_of_le h1 hp),
        testBit_false_of_lt (lt_of_lt_of_le h2 hp)]

def bitCount7 (w : ℕ) : ℕ :=
  (if w.testBit 0 then 1 else 0) + (if w.testBit 1 then 1 else 0) +
  (if w.testBit 2 then 1 else 0) + (if w.testBit 3 then 1 else 0) +
  (if w.testBit 4 then 1 else 0) + (if w.testBit 5 then 1 else 0) +
  (if w.testBit 6 then 1 else 0)

def bitSub7 (t w : ℕ) : Bool := (t &&& w) == t

def bitCovers7 (t w : ℕ) : Bool :=
  bitSub7 t w && decide (bitCount7 w ≤ bitCount7 t + 2)

def coverWords7 (t : ℕ) : List ℕ :=
  (List.range 128).filter (fun w => bitCovers7 t w)

private theorem univ_fin7_eq :
    (Finset.univ : Finset (Fin 7)) = ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by
  ext i
  fin_cases i <;> simp

theorem support7_card_eq_bitCount7 (w : ℕ) : (support 7 w).card = bitCount7 w := by
  unfold support bitCount7
  rw [Finset.card_filter, univ_fin7_eq]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [show Fin.val (3 : Fin 7) = 3 from rfl, show Fin.val (4 : Fin 7) = 4 from rfl,
    show Fin.val (5 : Fin 7) = 5 from rfl, show Fin.val (6 : Fin 7) = 6 from rfl]
  omega

theorem bitSub7_iff {t w : ℕ} (ht : t < 128) :
    bitSub7 t w = true ↔ support 7 t ⊆ support 7 w := by
  unfold bitSub7 support
  simp only [beq_iff_eq, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro heq i hi
    have hbit : (t &&& w).testBit i.val = true := heq.symm ▸ hi
    rw [Nat.testBit_and] at hbit
    exact (Bool.and_eq_true _ _ |>.mp hbit).2
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 7
    · cases htk : t.testBit k
      · simp
      · have hwk := @hsub ⟨k, hk⟩ htk
        simp [hwk]
    · have hp : 128 ≤ 2 ^ k := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [testBit_false_of_lt (lt_of_lt_of_le ht hp)]
      simp

theorem bitCovers7_iff {t w : ℕ} (ht : t < 128) :
    bitCovers7 t w = true ↔
      support 7 t ⊆ support 7 w ∧ (support 7 w).card ≤ (support 7 t).card + 2 := by
  unfold bitCovers7
  rw [Bool.and_eq_true, decide_eq_true_eq, bitSub7_iff ht,
      support7_card_eq_bitCount7 w, support7_card_eq_bitCount7 t]

theorem mem_coverWords7_iff {t w : ℕ} (ht : t < 128) (hw : w < 128) :
    w ∈ coverWords7 t ↔
      support 7 t ⊆ support 7 w ∧ (support 7 w).card ≤ (support 7 t).card + 2 := by
  unfold coverWords7
  rw [List.mem_filter, List.mem_range, bitCovers7_iff ht]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

theorem cover_clause_mem {C : Finset (Finset (Fin 7))} (hC : Covers Finset.univ C)
    {t : ℕ} (ht : t < 128)
    (hall : ∀ w ∈ coverWords7 t, codeVar C w → False) : False := by
  obtain ⟨c, hc, htc, hcc⟩ := hC.2 (support 7 t) (Finset.subset_univ _)
  have hwLt : wordOf c < 128 := wordOf_lt c
  have hsupp : support 7 (wordOf c) = c := support_wordOf c
  have hmem : wordOf c ∈ coverWords7 t :=
    (mem_coverWords7_iff ht hwLt).mpr ⟨hsupp.symm ▸ htc, hsupp.symm ▸ hcc⟩
  exact hall (wordOf c) hmem (by unfold codeVar; rw [hsupp]; exact hc)

theorem allOnes_mem_of_covers {C : Finset (Finset (Fin 7))} (hC : Covers Finset.univ C) :
    codeVar C 127 := by
  obtain ⟨c, hc, hsub, _⟩ := hC.2 Finset.univ Finset.Subset.rfl
  have hce : c = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ c) hsub
  have h127 : support 7 127 = Finset.univ := by
    ext i
    fin_cases i <;> decide
  unfold codeVar
  rw [h127]
  exact hce ▸ hc

def layerWords : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 2, 4, 8, 16, 32, 64]
  | 2 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96]
  | 3 => [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112]
  | 4 => [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120]
  | 5 => [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124]
  | 6 => [63, 95, 111, 119, 123, 125, 126]
  | _ => []

theorem layerWords_nodup (w : ℕ) (hw : w ≤ 6) : (layerWords w).Nodup := by
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_layerWords_iff (w : ℕ) (hw : w ≤ 6) (a : ℕ) :
    a ∈ layerWords w ↔ a < 128 ∧ bitCount7 a = w := by
  have hfwd : (layerWords w).all (fun x => decide (x < 128 ∧ bitCount7 x = w)) = true := by
    rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbwd : (List.range 128).all (fun x => decide (bitCount7 x ≠ w ∨ x ∈ layerWords w)) = true := by
    rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro ha
    exact of_decide_eq_true (List.all_eq_true.mp hfwd a ha)
  · rintro ⟨hlt, hbc⟩
    have hdisj := of_decide_eq_true (List.all_eq_true.mp hbwd a (List.mem_range.mpr hlt))
    exact hdisj.resolve_left (not_not.mpr hbc)

private theorem nodup_map_of_injOn {α β : Type*} {f : α → β} {l : List α}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons.mpr (Or.inl rfl)) hfb
    exact hnd.1 (hab ▸ hb)

open scoped Classical in
noncomputable def trueCount : List Prop → ℕ
  | [] => 0
  | p :: ps => (if p then 1 else 0) + trueCount ps

open scoped Classical in
noncomputable def seqAtLeast (ps : List Prop) (i j : ℕ) : Prop :=
  j + 1 ≤ trueCount (ps.take (i + 1))

private theorem take_succ_eq_append (ps : List Prop) (i : ℕ) (hi : i < ps.length) :
    ps.take (i + 1) = ps.take i ++ [ps[i]] := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact ih j (by simpa using hi)

open scoped Classical in
private theorem trueCount_append (xs ys : List Prop) :
    trueCount (xs ++ ys) = trueCount xs + trueCount ys := by
  induction xs with
  | nil => simp [trueCount]
  | cons p ps ih => simp [trueCount, ih]; omega

open scoped Classical in
private theorem trueCount_take_succ (ps : List Prop) (i : ℕ) (hi : i < ps.length) :
    trueCount (ps.take (i + 1)) = trueCount (ps.take i) + if ps[i] then 1 else 0 := by
  rw [take_succ_eq_append ps i hi, trueCount_append, trueCount, trueCount]
  simp

open scoped Classical in
private theorem trueCount_le_length (ps : List Prop) : trueCount ps ≤ ps.length := by
  induction ps with
  | nil => simp [trueCount]
  | cons p ps ih =>
    simp only [trueCount, List.length_cons]
    split_ifs <;> omega

open scoped Classical in
private theorem trueCount_take_le (ps : List Prop) (i : ℕ) :
    trueCount (ps.take i) ≤ i := by
  induction ps generalizing i with
  | nil => simp [trueCount]
  | cons p ps ih =>
    cases i with
    | zero => simp [trueCount]
    | succ j =>
      simp only [List.take_succ_cons, trueCount]
      have := ih j
      split_ifs <;> omega

open scoped Classical in
private theorem trueCount_take_le_total (ps : List Prop) (i : ℕ) :
    trueCount (ps.take i) ≤ trueCount ps := by
  induction ps generalizing i with
  | nil => simp [trueCount]
  | cons p ps ih =>
    cases i with
    | zero => simp [trueCount]
    | succ j =>
      simp only [List.take_succ_cons, trueCount]
      have := ih j
      omega

open scoped Classical in
theorem trueCount_map_mem {α : Type*} [DecidableEq α] (xs : List α) (S : Finset α)
    (hnd : xs.Nodup) :
    trueCount (xs.map (fun x => x ∈ S)) = (xs.toFinset.filter (fun x => x ∈ S)).card := by
  induction xs with
  | nil => simp [trueCount]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, trueCount, List.toFinset_cons]
    by_cases ha : a ∈ S
    · simp [Finset.filter_insert, ha, hnd.1, ih hnd.2, Nat.add_comm]
    · simp [Finset.filter_insert, ha, ih hnd.2]

open scoped Classical in
theorem layer_eq_trueCount (C : Finset (Finset (Fin 7))) (w : ℕ) (hw : w ≤ 6) :
    trueCount ((layerWords w).map (codeVar C)) = layer C w := by
  have hcomp : ((layerWords w).map (codeVar C)) =
      ((layerWords w).map (support 7)).map (fun c => c ∈ C) := by
    simp [List.map_map, Function.comp, codeVar]
  have hlt : ∀ a ∈ layerWords w, a < 128 := fun a ha => ((mem_layerWords_iff w hw a).mp ha).1
  have hnd : ((layerWords w).map (support 7)).Nodup :=
    nodup_map_of_injOn
      (fun a ha b hb heq => support7_injective_on (hlt a ha) (hlt b hb) heq)
      (layerWords_nodup w hw)
  rw [hcomp, trueCount_map_mem _ C hnd]
  unfold layer
  congr 1
  ext c
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    refine ⟨hc, ?_⟩
    rw [support7_card_eq_bitCount7]
    exact ((mem_layerWords_iff w hw a).mp ha).2
  · rintro ⟨hc, hcard⟩
    refine ⟨⟨wordOf c, ?_, support_wordOf c⟩, hc⟩
    refine (mem_layerWords_iff w hw (wordOf c)).mpr ⟨wordOf_lt c, ?_⟩
    rw [← support7_card_eq_bitCount7, support_wordOf]
    exact hcard

-- Clause lemmas matching CnfBuilder.addAtMost and CnfBuilder.addAtLeast.

open scoped Classical in
theorem atMost_zero_clause {ps : List Prop} (h : trueCount ps ≤ 0) {i : ℕ} (hi : i < ps.length) :
    ps[i] → False := by
  intro hp
  have hstep := trueCount_take_succ ps i hi
  have htot := trueCount_take_le_total ps (i + 1)
  rw [ite_eq_left hp] at hstep
  omega

open scoped Classical in
theorem atLeast_all_clause {ps : List Prop} (h : ps.length ≤ trueCount ps) {i : ℕ} (hi : i < ps.length) :
    (ps[i] → False) → False := by
  intro hnp
  have hstep := trueCount_take_succ ps i hi
  have hpre := trueCount_take_le ps i
  have hdrop : trueCount ps = trueCount (ps.take (i + 1)) + trueCount (ps.drop (i + 1)) := by
    rw [← trueCount_append, List.take_append_drop]
  have hrest : trueCount (ps.drop (i + 1)) ≤ ps.length - (i + 1) := by
    have hdlen : (ps.drop (i + 1)).length = ps.length - (i + 1) := by simp
    rw [← hdlen]
    exact trueCount_le_length (ps.drop (i + 1))
  rw [ite_eq_right hnp] at hstep
  omega

open scoped Classical in
theorem am_step {ps : List Prop} {i : ℕ} (hi : i < ps.length) :
    ps[i] → (seqAtLeast ps i 0 → False) → False := by
  intro hpi hnot
  unfold seqAtLeast at hnot
  have hstep := trueCount_take_succ ps i hi
  rw [ite_eq_left hpi] at hstep
  exact hnot (by omega)

open scoped Classical in
theorem am_monotone {ps : List Prop} {i j : ℕ} (hi1 : 1 ≤ i) (hiHi : i < ps.length) :
    seqAtLeast ps (i - 1) j → (seqAtLeast ps i j → False) → False := by
  intro hprev hnot
  unfold seqAtLeast at hprev hnot
  have hiEq : (i - 1) + 1 = i := by omega
  rw [hiEq] at hprev
  have hstep := trueCount_take_succ ps i hiHi
  exact hnot (by omega)

open scoped Classical in
theorem am_inc {ps : List Prop} {i j : ℕ} (hi1 : 1 ≤ i) (hiHi : i < ps.length) (hj1 : 1 ≤ j) :
    ps[i] → seqAtLeast ps (i - 1) (j - 1) → (seqAtLeast ps i j → False) → False := by
  intro hpi hprev hnot
  unfold seqAtLeast at hprev hnot
  have hiEq : (i - 1) + 1 = i := by omega
  have hjEq : (j - 1) + 1 = j := by omega
  rw [hiEq, hjEq] at hprev
  have hstep := trueCount_take_succ ps i hiHi
  rw [ite_eq_left hpi] at hstep
  exact hnot (by omega)

open scoped Classical in
theorem am_cap {ps : List Prop} {bound i : ℕ} (hbound : trueCount ps ≤ bound)
    (hb1 : 1 ≤ bound) (hiLo : bound ≤ i) (hiHi : i < ps.length) :
    ps[i] → seqAtLeast ps (i - 1) (bound - 1) → False := by
  intro hpi hprev
  unfold seqAtLeast at hprev
  have hiEq : (i - 1) + 1 = i := by omega
  have hbEq : (bound - 1) + 1 = bound := by omega
  rw [hiEq, hbEq] at hprev
  have hstep := trueCount_take_succ ps i hiHi
  have htot := trueCount_take_le_total ps (i + 1)
  rw [ite_eq_left hpi] at hstep
  omega

open scoped Classical in
theorem al_base {ps : List Prop} (h0 : 0 < ps.length) :
    seqAtLeast ps 0 0 → (ps[0] → False) → False := by
  intro hs hnp
  unfold seqAtLeast at hs
  have hstep := trueCount_take_succ ps 0 h0
  simp only [List.take_zero, trueCount, ite_eq_right hnp] at hstep
  omega

open scoped Classical in
theorem al_or {ps : List Prop} {i : ℕ} (hi1 : 1 ≤ i) (hiHi : i < ps.length) :
    seqAtLeast ps i 0 → (seqAtLeast ps (i - 1) 0 → False) → (ps[i] → False) → False := by
  intro hs hnotP hnp
  unfold seqAtLeast at hs hnotP
  have hiEq : (i - 1) + 1 = i := by omega
  rw [hiEq] at hnotP
  have hstep := trueCount_take_succ ps i hiHi
  rw [ite_eq_right hnp] at hstep
  exact hnotP (by omega)

open scoped Classical in
theorem al_prev {ps : List Prop} {i j : ℕ} (hi1 : 1 ≤ i) (hiHi : i < ps.length) (hj1 : 1 ≤ j) :
    seqAtLeast ps i j → (seqAtLeast ps (i - 1) j → False) → (seqAtLeast ps (i - 1) (j - 1) → False) → False := by
  intro hs hnot1 hnot2
  unfold seqAtLeast at hs hnot1 hnot2
  have hiEq : (i - 1) + 1 = i := by omega
  have hjEq : (j - 1) + 1 = j := by omega
  rw [hiEq] at hnot1 hnot2
  rw [hjEq] at hnot2
  have hstep := trueCount_take_succ ps i hiHi
  by_cases hpi : ps[i]
  · rw [ite_eq_left hpi] at hstep; exact hnot2 (by omega)
  · rw [ite_eq_right hpi] at hstep; exact hnot1 (by omega)

open scoped Classical in
theorem al_self {ps : List Prop} {i j : ℕ} (hi1 : 1 ≤ i) (hiHi : i < ps.length) :
    seqAtLeast ps i j → (seqAtLeast ps (i - 1) j → False) → (ps[i] → False) → False := by
  intro hs hnot hnp
  unfold seqAtLeast at hs hnot
  have hiEq : (i - 1) + 1 = i := by omega
  rw [hiEq] at hnot
  have hstep := trueCount_take_succ ps i hiHi
  rw [ite_eq_right hnp] at hstep
  exact hnot (by omega)

open scoped Classical in
theorem al_diag_prev {ps : List Prop} {i : ℕ} (hi1 : 1 ≤ i) (hiHi : i < ps.length) :
    seqAtLeast ps i i → (seqAtLeast ps (i - 1) (i - 1) → False) → False := by
  intro hs hnot
  unfold seqAtLeast at hs hnot
  have hiEq : (i - 1) + 1 = i := by omega
  rw [hiEq] at hnot
  have hstep := trueCount_take_succ ps i hiHi
  have hpre := trueCount_take_le ps i
  by_cases hpi : ps[i]
  · rw [ite_eq_left hpi] at hstep; exact hnot (by omega)
  · rw [ite_eq_right hpi] at hstep; omega

open scoped Classical in
theorem al_diag_self {ps : List Prop} {i : ℕ} (_hi1 : 1 ≤ i) (hiHi : i < ps.length) :
    seqAtLeast ps i i → (ps[i] → False) → False := by
  intro hs hnp
  unfold seqAtLeast at hs
  have hstep := trueCount_take_succ ps i hiHi
  have hpre := trueCount_take_le ps i
  rw [ite_eq_right hnp] at hstep
  omega

open scoped Classical in
theorem al_final {ps : List Prop} {bound : ℕ} (hbound : bound ≤ trueCount ps)
    (hb1 : 1 ≤ bound) (hbm : bound ≤ ps.length) :
    (seqAtLeast ps (ps.length - 1) (bound - 1) → False) → False := by
  intro hnot
  unfold seqAtLeast at hnot
  have hlEq : (ps.length - 1) + 1 = ps.length := by omega
  have hbEq : (bound - 1) + 1 = bound := by omega
  rw [hlEq, hbEq, List.take_length] at hnot
  exact hnot hbound

end FiniteGeometry.AsymmetricCover
