import FiniteGeometry.AsymmetricCoverCore

namespace FiniteGeometry.AsymmetricCover

open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem no_cover_edge_lemma {C : Finset (Finset (Fin 7))}
    (hC : Covers Finset.univ C)
    (h2 : layer C 2 ≤ 1) (h3 : layer C 3 = 3) (h4 : layer C 4 = 2) : False := by
  classical
  let U2 : Finset (Finset (Fin 7)) := Finset.univ.powersetCard 2
  let W2 : Finset (Finset (Fin 7)) := C.filter (fun c => c.card = 2)
  let W3 : Finset (Finset (Fin 7)) := C.filter (fun c => c.card = 3)
  let W4 : Finset (Finset (Fin 7)) := C.filter (fun c => c.card = 4)
  let S : Finset (Finset (Fin 7)) := C.filter (fun c => 2 ≤ c.card ∧ c.card ≤ 4)
  have hDegPos : ∀ p ∈ U2, 1 ≤ (S.filter (fun c => p ⊆ c)).card := by
    intro p hp
    have hpCard : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    obtain ⟨c, hc, hpc, hcc⟩ := hC.2 p (Finset.subset_univ _)
    have hcLo : 2 ≤ c.card := by
      have := Finset.card_le_card hpc
      omega
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hc, hcLo, by omega⟩
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, hpc⟩⟩
  have hDouble : ∑ p ∈ U2, (S.filter (fun c => p ⊆ c)).card = ∑ c ∈ S, c.card.choose 2 := by
    have hl : ∑ p ∈ U2, (S.filter (fun c => p ⊆ c)).card =
        ∑ p ∈ U2, ∑ c ∈ S, if p ⊆ c then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.card_filter]
    rw [hl, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.card_filter]
    have he : U2.filter (fun p => p ⊆ c) = c.powersetCard 2 := by
      ext p
      simp only [U2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [he, Finset.card_powersetCard]
  have hSumS : ∑ c ∈ S, c.card.choose 2 = layer C 2 + 3 * layer C 3 + 6 * layer C 4 := by
    have hDisj23 : Disjoint W2 W3 := by
      rw [Finset.disjoint_left]
      intro c hc2 hc3
      have e2 := (Finset.mem_filter.mp hc2).2
      have e3 := (Finset.mem_filter.mp hc3).2
      omega
    have hDisj234 : Disjoint (W2 ∪ W3) W4 := by
      rw [Finset.disjoint_left]
      intro c hc23 hc4
      have e4 := (Finset.mem_filter.mp hc4).2
      rcases Finset.mem_union.mp hc23 with hc2 | hc3
      · have e2 := (Finset.mem_filter.mp hc2).2; omega
      · have e3 := (Finset.mem_filter.mp hc3).2; omega
    have hSU : S = (W2 ∪ W3) ∪ W4 := by
      ext c
      simp only [S, W2, W3, W4, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hc, hlo, hhi⟩
        rcases (by omega : c.card = 2 ∨ c.card = 3 ∨ c.card = 4) with h | h | h
        · exact Or.inl (Or.inl ⟨hc, h⟩)
        · exact Or.inl (Or.inr ⟨hc, h⟩)
        · exact Or.inr ⟨hc, h⟩
      · rintro ((⟨hc, h⟩ | ⟨hc, h⟩) | ⟨hc, h⟩) <;> exact ⟨hc, by omega, by omega⟩
    rw [hSU, Finset.sum_union hDisj234, Finset.sum_union hDisj23]
    have s2 : ∑ c ∈ W2, c.card.choose 2 = layer C 2 := by
      have hc : ∑ c ∈ W2, c.card.choose 2 = ∑ _c ∈ W2, 1 := by
        apply Finset.sum_congr rfl
        intro c hcw
        rw [(Finset.mem_filter.mp hcw).2]
        decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    have s3 : ∑ c ∈ W3, c.card.choose 2 = 3 * layer C 3 := by
      have hc : ∑ c ∈ W3, c.card.choose 2 = ∑ _c ∈ W3, 3 := by
        apply Finset.sum_congr rfl
        intro c hcw
        rw [(Finset.mem_filter.mp hcw).2]
        decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    have s4 : ∑ c ∈ W4, c.card.choose 2 = 6 * layer C 4 := by
      have hc : ∑ c ∈ W4, c.card.choose 2 = ∑ _c ∈ W4, 6 := by
        apply Finset.sum_congr rfl
        intro c hcw
        rw [(Finset.mem_filter.mp hcw).2]
        decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    rw [s2, s3, s4]
  have hExcess : ∑ p ∈ U2, ((S.filter (fun c => p ⊆ c)).card - 1) ≤ 1 := by
    have hAdd : ∑ p ∈ U2, ((S.filter (fun c => p ⊆ c)).card - 1) + U2.card =
        ∑ p ∈ U2, (S.filter (fun c => p ⊆ c)).card := by
      have h1 : U2.card = ∑ _p ∈ U2, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have := hDegPos p hp
      omega
    have hU2Card : U2.card = 21 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    omega
  have hPairGe2 : ∀ {c1 c2 p : Finset (Fin 7)},
      c1 ∈ S → c2 ∈ S → c1 ≠ c2 → p ⊆ c1 → p ⊆ c2 →
      2 ≤ (S.filter (fun c => p ⊆ c)).card := by
    intro c1 c2 p hc1 hc2 hne hp1 hp2
    have hsub : ({c1, c2} : Finset (Finset (Fin 7))) ⊆ S.filter (fun c => p ⊆ c) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hc1, hp1⟩
      · exact Finset.mem_filter.mpr ⟨hc2, hp2⟩
    calc 2 = ({c1, c2} : Finset (Finset (Fin 7))).card := by rw [Finset.card_pair hne]
      _ ≤ (S.filter (fun c => p ⊆ c)).card := Finset.card_le_card hsub
  have hTripleGe3 : ∀ {c1 c2 c3 p : Finset (Fin 7)},
      c1 ∈ S → c2 ∈ S → c3 ∈ S → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      p ⊆ c1 → p ⊆ c2 → p ⊆ c3 →
      3 ≤ (S.filter (fun c => p ⊆ c)).card := by
    intro c1 c2 c3 p hc1 hc2 hc3 h12 h13 h23 hp1 hp2 hp3
    have hsub : ({c1, c2, c3} : Finset (Finset (Fin 7))) ⊆ S.filter (fun c => p ⊆ c) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hc1, hp1⟩
      · exact Finset.mem_filter.mpr ⟨hc2, hp2⟩
      · exact Finset.mem_filter.mpr ⟨hc3, hp3⟩
    calc 3 = ({c1, c2, c3} : Finset (Finset (Fin 7))).card := by simp [h12, h13, h23]
      _ ≤ (S.filter (fun c => p ⊆ c)).card := Finset.card_le_card hsub
  have hAtMostOne : ∀ {c1 c2 d1 d2 : Finset (Fin 7)},
      c1 ∈ S → c2 ∈ S → d1 ∈ S → d2 ∈ S →
      c1 ≠ c2 → d1 ≠ d2 →
      2 ≤ (c1 ∩ c2).card → 2 ≤ (d1 ∩ d2).card →
      (d1 = c1 ∧ d2 = c2) ∨ (d1 = c2 ∧ d2 = c1) := by
    intro c1 c2 d1 d2 hc1 hc2 hd1 hd2 hneC hneD hiC hiD
    obtain ⟨p, hp⟩ := Finset.exists_subset_card_eq hiC
    obtain ⟨q, hq⟩ := Finset.exists_subset_card_eq hiD
    have hpU : p ∈ U2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp.2⟩
    have hqU : q ∈ U2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq.2⟩
    have hp1 : p ⊆ c1 := hp.1.trans Finset.inter_subset_left
    have hp2 : p ⊆ c2 := hp.1.trans Finset.inter_subset_right
    have hq1 : q ⊆ d1 := hq.1.trans Finset.inter_subset_left
    have hq2 : q ⊆ d2 := hq.1.trans Finset.inter_subset_right
    have hdP := hPairGe2 hc1 hc2 hneC hp1 hp2
    have hdQ := hPairGe2 hd1 hd2 hneD hq1 hq2
    by_cases hpq : p = q
    · subst hpq
      by_cases h1 : d1 = c1
      · by_cases h2c : d2 = c2
        · exact Or.inl ⟨h1, h2c⟩
        · have h21 : d2 ≠ c1 := h1 ▸ hneD.symm
          have h3c := hTripleGe3 hc1 hc2 hd2 hneC (Ne.symm h21) (Ne.symm h2c) hp1 hp2 hq2
          have hle := Finset.single_le_sum
            (f := fun x => (S.filter (fun c => x ⊆ c)).card - 1)
            (fun _ _ => Nat.zero_le _) hpU
          omega
      · by_cases h12 : d1 = c2
        · by_cases h21 : d2 = c1
          · exact Or.inr ⟨h12, h21⟩
          · have h22 : d2 ≠ c2 := h12 ▸ hneD.symm
            have h3c := hTripleGe3 hc1 hc2 hd2 hneC (Ne.symm h21) (Ne.symm h22) hp1 hp2 hq2
            have hle := Finset.single_le_sum
              (f := fun x => (S.filter (fun c => x ⊆ c)).card - 1)
              (fun _ _ => Nat.zero_le _) hpU
            omega
        · have h3c := hTripleGe3 hc1 hc2 hd1 hneC (Ne.symm h1) (Ne.symm h12) hp1 hp2 hq1
          have hle := Finset.single_le_sum
            (f := fun x => (S.filter (fun c => x ⊆ c)).card - 1)
            (fun _ _ => Nat.zero_le _) hpU
          omega
    · have hsubU : ({p, q} : Finset (Finset (Fin 7))) ⊆ U2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun x => (S.filter (fun c => x ⊆ c)).card - 1) hsubU (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hpq] at hsum2
      omega
  have hCardLe2 : ∀ {c1 c2 : Finset (Fin 7)}, c1 ∈ S → c2 ∈ S → c1 ≠ c2 → (c1 ∩ c2).card ≤ 2 := by
    intro c1 c2 hc1 hc2 hne
    by_contra hgt
    have h3le : 3 ≤ (c1 ∩ c2).card := by omega
    have hch : (3 : ℕ).choose 2 = 3 := by decide
    have hpc : 1 < ((c1 ∩ c2).powersetCard 2).card := by
      rw [Finset.card_powersetCard]
      have := Nat.choose_le_choose 2 h3le
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hpc
    have hp' := Finset.mem_powersetCard.mp hp
    have hq' := Finset.mem_powersetCard.mp hq
    have hpU : p ∈ U2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp'.2⟩
    have hqU : q ∈ U2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq'.2⟩
    have hdP := hPairGe2 hc1 hc2 hne (hp'.1.trans Finset.inter_subset_left) (hp'.1.trans Finset.inter_subset_right)
    have hdQ := hPairGe2 hc1 hc2 hne (hq'.1.trans Finset.inter_subset_left) (hq'.1.trans Finset.inter_subset_right)
    have hsubU : ({p, q} : Finset (Finset (Fin 7))) ⊆ U2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x => (S.filter (fun c => x ⊆ c)).card - 1) hsubU (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hpq] at hsum2
    omega
  have hW3Card : W3.card = 3 := h3
  have hW4Card : W4.card = 2 := h4
  have hW3Sub : W3 ⊆ S := by
    intro c hc
    have h := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨h.1, by omega, by omega⟩
  have hW4Sub : W4 ⊆ S := by
    intro c hc
    have h := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨h.1, by omega, by omega⟩
  obtain ⟨q1, hq1, q2, hq2, hqne⟩ := Finset.one_lt_card.mp (by rw [hW4Card]; omega : 1 < W4.card)
  have hq1c : q1.card = 4 := (Finset.mem_filter.mp hq1).2
  have hq2c : q2.card = 4 := (Finset.mem_filter.mp hq2).2
  have hq1S : q1 ∈ S := hW4Sub hq1
  have hq2S : q2 ∈ S := hW4Sub hq2
  have hinc := Finset.card_union_add_card_inter q1 q2
  have hunionLe : (q1 ∪ q2).card ≤ 7 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hInterLe := hCardLe2 hq1S hq2S hqne
  rcases (by omega : (q1 ∩ q2).card = 2 ∨ (q1 ∩ q2).card = 1) with hI2 | hI1
  · have hcomp : (Finset.univ \ (q1 ∪ q2)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hcomp
    have hvNotU : v ∉ q1 ∪ q2 :=
      (Finset.mem_sdiff.mp (hvEq ▸ Finset.mem_singleton_self v)).2
    have hW3Props : ∀ t ∈ W3, v ∈ t ∧ (t ∩ (q1 \ q2)).Nonempty := by
      intro t ht
      have htS : t ∈ S := hW3Sub ht
      have htc : t.card = 3 := (Finset.mem_filter.mp ht).2
      have htne1 : t ≠ q1 := fun he => by subst he; omega
      have htne2 : t ≠ q2 := fun he => by subst he; omega
      have hInter1 : (t ∩ q1).card ≤ 1 := by
        by_contra hgt
        have := hAtMostOne hq1S hq2S htS hq1S hqne htne1 (by omega) (by omega)
        rcases this with ⟨he, _⟩ | ⟨he, _⟩ <;> (subst he; omega)
      have hInter2 : (t ∩ q2).card ≤ 1 := by
        by_contra hgt
        have := hAtMostOne hq1S hq2S htS hq2S hqne htne2 (by omega) (by omega)
        rcases this with ⟨he, _⟩ | ⟨he, _⟩ <;> (subst he; omega)
      have hSubT : t ⊆ (t ∩ q1) ∪ (t ∩ q2) ∪ {v} := by
        intro x hx
        by_cases hx1 : x ∈ q1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩))
        · by_cases hx2 : x ∈ q2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩))
          · have hxv : x ∈ Finset.univ \ (q1 ∪ q2) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx1, hx2]⟩
            rw [hvEq] at hxv
            exact Finset.mem_union_right _ hxv
      have hCardBound : t.card ≤ (t ∩ q1).card + (t ∩ q2).card + 1 := by
        calc t.card ≤ ((t ∩ q1) ∪ (t ∩ q2) ∪ {v}).card := Finset.card_le_card hSubT
          _ ≤ ((t ∩ q1) ∪ (t ∩ q2)).card + ({v} : Finset (Fin 7)).card := Finset.card_union_le _ _
          _ ≤ (t ∩ q1).card + (t ∩ q2).card + 1 := by
              have := Finset.card_union_le (t ∩ q1) (t ∩ q2)
              simp only [Finset.card_singleton]
              omega
      have hvT : v ∈ t := by
        by_contra hnv
        have hSubNoV : t ⊆ (t ∩ q1) ∪ (t ∩ q2) := by
          intro x hx
          rcases Finset.mem_union.mp (hSubT hx) with hxy | hxv
          · exact hxy
          · exact False.elim (hnv (Finset.mem_singleton.mp hxv ▸ hx))
        have hle := (Finset.card_le_card hSubNoV).trans (Finset.card_union_le (t ∩ q1) (t ∩ q2))
        omega
      have hNoTriple : ∀ x, x ∈ t ∩ q1 → x ∉ q2 := by
        intro x hx12 hx2
        have hmemI : x ∈ (t ∩ q1) ∩ (t ∩ q2) :=
          Finset.mem_inter.mpr ⟨hx12, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx12).1, hx2⟩⟩
        have hposI : 1 ≤ ((t ∩ q1) ∩ (t ∩ q2)).card := Finset.card_pos.mpr ⟨x, hmemI⟩
        have hincT := Finset.card_union_add_card_inter (t ∩ q1) (t ∩ q2)
        have hleT : t.card ≤ ((t ∩ q1) ∪ (t ∩ q2)).card + ({v} : Finset (Fin 7)).card :=
          (Finset.card_le_card hSubT).trans (Finset.card_union_le _ _)
        simp only [Finset.card_singleton] at hleT
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (t ∩ q1).card)
      refine ⟨hvT, u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).2, hNoTriple u hu⟩⟩⟩
    let f : Finset (Fin 7) → Fin 7 := fun t =>
      if h : (t ∩ (q1 \ q2)).Nonempty then h.choose else 0
    have hfSpec : ∀ t ∈ W3, f t ∈ t ∩ (q1 \ q2) := by
      intro t ht
      have hne := (hW3Props t ht).2
      change (if h : (t ∩ (q1 \ q2)).Nonempty then h.choose else 0) ∈ t ∩ (q1 \ q2)
      rw [dite_eq_left hne]
      exact hne.choose_spec
    have hImgSub : W3.image f ⊆ q1 \ q2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact (Finset.mem_inter.mp (hfSpec t ht)).2
    have hInjOn : Set.InjOn f ↑W3 := by
      intro t1 ht1 t2 ht2 hfeq
      by_contra hne
      have ht1S : t1 ∈ S := hW3Sub ht1
      have ht2S : t2 ∈ S := hW3Sub ht2
      have ht1c : t1.card = 3 := (Finset.mem_filter.mp ht1).2
      have hv1 := (hW3Props t1 ht1).1
      have hv2 := (hW3Props t2 ht2).1
      have hu1 := Finset.mem_inter.mp (hfSpec t1 ht1)
      have hu2 := Finset.mem_inter.mp (hfSpec t2 ht2)
      have huv : f t1 ≠ v := fun he =>
        hvNotU (Finset.mem_union_left q2 (he ▸ (Finset.mem_sdiff.mp hu1.2).1))
      have hPairSub : ({f t1, v} : Finset (Fin 7)) ⊆ t1 ∩ t2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hu1.1, hfeq ▸ hu2.1⟩
        · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
      have h2le : 2 ≤ (t1 ∩ t2).card := by
        calc 2 = ({f t1, v} : Finset (Fin 7)).card := by rw [Finset.card_pair huv]
          _ ≤ (t1 ∩ t2).card := Finset.card_le_card hPairSub
      rcases hAtMostOne hq1S hq2S ht1S ht2S hqne hne (by omega) h2le with ⟨he, _⟩ | ⟨he, _⟩ <;>
        (subst he; omega)
    have hq1DiffCard : (q1 \ q2).card = 2 := by
      have hDisjD : Disjoint (q1 \ q2) (q1 ∩ q2) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hUnionD : (q1 \ q2) ∪ (q1 ∩ q2) = q1 := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hx2 : x ∈ q2
          · exact Or.inr ⟨h, hx2⟩
          · exact Or.inl ⟨h, hx2⟩
      have hSumD := Finset.card_union_of_disjoint hDisjD
      rw [hUnionD] at hSumD
      omega
    have hCardLe : W3.card ≤ (q1 \ q2).card := by
      rw [← Finset.card_image_of_injOn hInjOn]
      exact Finset.card_le_card hImgSub
    omega
  · have hqUniv : q1 ∪ q2 = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    obtain ⟨t1, ht1, t2, ht2, htne⟩ := Finset.one_lt_card.mp (by rw [hW3Card]; omega : 1 < W3.card)
    have ht1S : t1 ∈ S := hW3Sub ht1
    have ht2S : t2 ∈ S := hW3Sub ht2
    have ht1c : t1.card = 3 := (Finset.mem_filter.mp ht1).2
    have ht2c : t2.card = 3 := (Finset.mem_filter.mp ht2).2
    have hCovT : ∀ t ∈ W3, 2 ≤ (t ∩ q1).card ∨ 2 ≤ (t ∩ q2).card := by
      intro t ht
      have hsub : t ⊆ (t ∩ q1) ∪ (t ∩ q2) := by
        intro x hx
        have hxu : x ∈ q1 ∪ q2 := hqUniv.symm ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hxu with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le (t ∩ q1) (t ∩ q2))
      have htc : t.card = 3 := (Finset.mem_filter.mp ht).2
      omega
    have ht1q1 : t1 ≠ q1 := fun he => by subst he; omega
    have ht1q2 : t1 ≠ q2 := fun he => by subst he; omega
    have ht2q1 : t2 ≠ q1 := fun he => by subst he; omega
    have ht2q2 : t2 ≠ q2 := fun he => by subst he; omega
    rcases hCovT t1 ht1 with h1 | h1 <;> rcases hCovT t2 ht2 with h2 | h2
    · rcases hAtMostOne ht1S hq1S ht2S hq1S ht1q1 ht2q1 h1 h2 with ⟨he, _⟩ | ⟨he, _⟩
      · exact htne he.symm
      · subst he; omega
    · rcases hAtMostOne ht1S hq1S ht2S hq2S ht1q1 ht2q2 h1 h2 with ⟨_, he⟩ | ⟨he, _⟩
      · exact hqne he.symm
      · subst he; omega
    · rcases hAtMostOne ht1S hq2S ht2S hq1S ht1q2 ht2q1 h1 h2 with ⟨_, he⟩ | ⟨he, _⟩
      · exact hqne he
      · subst he; omega
    · rcases hAtMostOne ht1S hq2S ht2S hq2S ht1q2 ht2q2 h1 h2 with ⟨he, _⟩ | ⟨he, _⟩
      · exact htne he.symm
      · subst he; omega

-- S_7 symmetry reduction for the three pinned bottom-layer profile families.

private def permCode (σ : Equiv.Perm (Fin 7)) (C : Finset (Finset (Fin 7))) :
    Finset (Finset (Fin 7)) :=
  C.image (fun c => c.map σ.toEmbedding)

private theorem covers_permCode (σ : Equiv.Perm (Fin 7)) {C : Finset (Finset (Fin 7))}
    (hC : Covers Finset.univ C) : Covers Finset.univ (permCode σ C) := by
  constructor
  · intro c _
    exact Finset.subset_univ c
  · intro x _
    let y : Finset (Fin 7) := x.map σ.symm.toEmbedding
    obtain ⟨c, hc, hyc, hcard⟩ := hC.2 y (Finset.subset_univ _)
    refine ⟨c.map σ.toEmbedding, Finset.mem_image_of_mem _ hc, ?_, ?_⟩
    · intro i hi
      have hsy : σ.symm i ∈ y := Finset.mem_map.mpr ⟨i, hi, rfl⟩
      exact Finset.mem_map.mpr ⟨σ.symm i, hyc hsy, σ.apply_symm_apply i⟩
    · simp only [Finset.card_map, y] at hcard ⊢
      exact hcard

private theorem card_permCode (σ : Equiv.Perm (Fin 7)) (C : Finset (Finset (Fin 7))) :
    (permCode σ C).card = C.card :=
  Finset.card_image_of_injective C (Finset.map_injective σ.toEmbedding)

private theorem layer_permCode (σ : Equiv.Perm (Fin 7)) (C : Finset (Finset (Fin 7))) (w : ℕ) :
    layer (permCode σ C) w = layer C w := by
  unfold layer
  have heq : (permCode σ C).filter (fun c => c.card = w) =
      (C.filter (fun c => c.card = w)).image (fun c => c.map σ.toEmbedding) := by
    ext c
    simp only [permCode, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hcw⟩
      exact ⟨b, ⟨hb, by simpa using hcw⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hbw⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, by simpa using hbw⟩
  rw [heq, Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]

private theorem permCode_codeVar {σ : Equiv.Perm (Fin 7)} {C : Finset (Finset (Fin 7))}
    {c : Finset (Fin 7)} {w : ℕ} (hc : c ∈ C)
    (heq : ∀ i : Fin 7, i ∈ c ↔ σ i ∈ support 7 w) :
    codeVar (permCode σ C) w := by
  refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
  ext j
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (heq i).mp hi
  · intro hj
    exact ⟨σ.symm j, (heq (σ.symm j)).mpr (by simpa using hj), σ.apply_symm_apply j⟩

private theorem exists_perm_of_seven {x0 x1 x2 x3 x4 x5 x6 : Fin 7}
    (hUniv : ({x0, x1, x2, x3, x4, x5, x6} : Finset (Fin 7)) = Finset.univ) :
    ∃ σ : Equiv.Perm (Fin 7),
      σ x0 = 0 ∧ σ x1 = 1 ∧ σ x2 = 2 ∧ σ x3 = 3 ∧ σ x4 = 4 ∧ σ x5 = 5 ∧ σ x6 = 6 := by
  let f : Fin 7 → Fin 7 := fun
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6
  have hfSurj : Function.Surjective f := by
    intro y
    have hy : y ∈ ({x0, x1, x2, x3, x4, x5, x6} : Finset (Fin 7)) := by
      rw [hUniv]
      exact Finset.mem_univ y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  let e : Equiv.Perm (Fin 7) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hfSurj, rfl⟩)
  refine ⟨e.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact e.symm_apply_eq.mpr rfl

private theorem mem_supp1 (j : Fin 7) : j ∈ support 7 1 ↔ j = 0 := by fin_cases j <;> decide
private theorem mem_supp3 (j : Fin 7) : j ∈ support 7 3 ↔ j = 0 ∨ j = 1 := by fin_cases j <;> decide
private theorem mem_supp12 (j : Fin 7) : j ∈ support 7 12 ↔ j = 2 ∨ j = 3 := by fin_cases j <;> decide
private theorem mem_supp14 (j : Fin 7) : j ∈ support 7 14 ↔ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
private theorem mem_supp28 (j : Fin 7) : j ∈ support 7 28 ↔ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> decide
private theorem mem_supp112 (j : Fin 7) : j ∈ support 7 112 ↔ j = 4 ∨ j = 5 ∨ j = 6 := by fin_cases j <;> decide

private theorem layout_0012_uv {C : Finset (Finset (Fin 7))} {u v1 v2 : Finset (Fin 7)} {p : Fin 7}
    (hC : Covers Finset.univ C) (huM : u ∈ C) (hv1M : v1 ∈ C) (hv2M : v2 ∈ C)
    (huc : u.card = 2) (hv1c : v1.card = 3) (hv2c : v2.card = 3)
    (hpu : p ∈ u) (hpv1 : p ∈ v1) (hUniv : u ∪ v1 ∪ v2 = Finset.univ) :
    ∃ C' : Finset (Finset (Fin 7)),
      Covers Finset.univ C' ∧ C'.card = C.card ∧ (∀ w, layer C' w = layer C w) ∧
      codeVar C' 3 ∧ codeVar C' 14 ∧ codeVar C' 112 := by
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hpu, huc])
  have huEq : u = {x0, p} := by
    rw [← Finset.insert_erase hpu, hx0, Finset.pair_comm]
  obtain ⟨x2, x3, _, hx23⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hpv1, hv1c])
  have hv1Eq : v1 = {p, x2, x3} := by
    rw [← Finset.insert_erase hpv1, hx23]
  obtain ⟨x4, x5, x6, _, _, _, hv2Eq⟩ := Finset.card_eq_three.mp hv2c
  have h7 : ({x0, p, x2, x3, x4, x5, x6} : Finset (Fin 7)) = Finset.univ := by
    rw [← hUniv, huEq, hv1Eq, hv2Eq]
    ext a
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨σ, h0, h1, h2, h3, h4, h5, h6⟩ := exists_perm_of_seven h7
  refine ⟨permCode σ C, covers_permCode σ hC, card_permCode σ C, layer_permCode σ C, ?_, ?_, ?_⟩
  · exact permCode_codeVar huM fun i => by
      rw [huEq, mem_supp3, ← h0, ← h1]
      simp [σ.injective.eq_iff]
  · exact permCode_codeVar hv1M fun i => by
      rw [hv1Eq, mem_supp14, ← h1, ← h2, ← h3]
      simp [σ.injective.eq_iff]
  · exact permCode_codeVar hv2M fun i => by
      rw [hv2Eq, mem_supp112, ← h4, ← h5, ← h6]
      simp [σ.injective.eq_iff]

theorem layout_0012 {C : Finset (Finset (Fin 7))}
    (hC : Covers Finset.univ C)
    (_h0 : layer C 0 = 0) (h1 : layer C 1 = 0) (h2 : layer C 2 = 1) (h3 : layer C 3 = 2) :
    (∃ C' : Finset (Finset (Fin 7)),
      Covers Finset.univ C' ∧ C'.card = C.card ∧ (∀ w, layer C' w = layer C w) ∧
      codeVar C' 3 ∧ codeVar C' 14 ∧ codeVar C' 112) ∨
    (∃ C' : Finset (Finset (Fin 7)),
      Covers Finset.univ C' ∧ C'.card = C.card ∧ (∀ w, layer C' w = layer C w) ∧
      codeVar C' 3 ∧ codeVar C' 28 ∧ codeVar C' 112) := by
  classical
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp h2
  have huF := Finset.mem_filter.mp (huEq ▸ Finset.mem_singleton_self u)
  obtain ⟨v1, hv1F, v2, hv2F, hvne⟩ := Finset.one_lt_card.mp (by rw [h3]; omega : 1 < layer C 3)
  have hv1P := Finset.mem_filter.mp hv1F
  have hv2P := Finset.mem_filter.mp hv2F
  have hUniv : u ∪ v1 ∪ v2 = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨c, hc, hic, hcard⟩ := hC.2 {i} (Finset.subset_univ _)
    have hlo : 1 ≤ c.card := by
      have := Finset.card_le_card hic
      simpa using this
    have hhi : c.card ≤ 3 := by simpa using hcard
    have hne1 : c.card ≠ 1 := by
      intro h1c
      have hpos : 0 < layer C 1 := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, h1c⟩⟩
      omega
    have hci : i ∈ c := hic (Finset.mem_singleton_self i)
    rcases (by omega : c.card = 2 ∨ c.card = 3) with h2c | h3c
    · have hcu : c ∈ ({u} : Finset (Finset (Fin 7))) := huEq ▸ Finset.mem_filter.mpr ⟨hc, h2c⟩
      exact Or.inl (Or.inl (Finset.mem_singleton.mp hcu ▸ hci))
    · have hpairEq : C.filter (fun d => d.card = 3) = {v1, v2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> assumption
        · rw [Finset.card_pair hvne]
          exact le_of_eq h3
      have hcv : c ∈ ({v1, v2} : Finset (Finset (Fin 7))) :=
        hpairEq ▸ Finset.mem_filter.mpr ⟨hc, h3c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcv
      rcases hcv with rfl | rfl
      · exact Or.inl (Or.inr hci)
      · exact Or.inr hci
  let mult : Fin 7 → ℕ := fun i =>
    (if i ∈ u then 1 else 0) + (if i ∈ v1 then 1 else 0) + (if i ∈ v2 then 1 else 0)
  have hPos : ∀ i : Fin 7, 1 ≤ mult i := by
    intro i
    have hi : i ∈ u ∪ v1 ∪ v2 := hUniv.symm ▸ Finset.mem_univ i
    simp only [Finset.mem_union] at hi
    rcases hi with (h | h) | h <;> simp [mult, h] <;> omega
  have hSumCard : ∀ s : Finset (Fin 7), (∑ i : Fin 7, if i ∈ s then 1 else 0) = s.card := by
    intro s
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hSum : ∑ i : Fin 7, mult i = 8 := by
    simp only [mult, Finset.sum_add_distrib, hSumCard, huF.2, hv1P.2, hv2P.2]
  have hExcess : ∑ i : Fin 7, (mult i - 1) = 1 := by
    have hAdd : ∑ i : Fin 7, (mult i - 1) + (Finset.univ : Finset (Fin 7)).card =
        ∑ i : Fin 7, mult i := by
      have h1 : (Finset.univ : Finset (Fin 7)).card = ∑ _i : Fin 7, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := hPos i
      omega
    have h7 : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega
  obtain ⟨p, _, hpNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin 7, (mult i - 1) ≠ 0)
  have hleP : mult p - 1 ≤ ∑ i : Fin 7, (mult i - 1) :=
    Finset.single_le_sum (f := fun i => mult i - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hmp : mult p = 2 := by omega
  by_cases hpu : p ∈ u <;> by_cases hpv1 : p ∈ v1 <;> by_cases hpv2 : p ∈ v2
  · simp [mult, hpu, hpv1, hpv2] at hmp
  · exact Or.inl (layout_0012_uv hC huF.1 hv1P.1 hv2P.1 huF.2 hv1P.2 hv2P.2 hpu hpv1 hUniv)
  · have hUniv' : u ∪ v2 ∪ v1 = Finset.univ := by
      rw [← hUniv]
      ext a
      simp only [Finset.mem_union]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    exact Or.inl (layout_0012_uv hC huF.1 hv2P.1 hv1P.1 huF.2 hv2P.2 hv1P.2 hpu hpv2 hUniv')
  · simp [mult, hpu, hpv1, hpv2] at hmp
  · obtain ⟨x0, x1, _, huEq⟩ := Finset.card_eq_two.mp huF.2
    obtain ⟨x2, x3, _, hv1e⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hpv1, hv1P.2])
    have hv1Eq : v1 = {x2, x3, p} := by
      rw [← Finset.insert_erase hpv1, hv1e]
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
    obtain ⟨x5, x6, _, hv2e⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hpv2, hv2P.2])
    have hv2Eq : v2 = {p, x5, x6} := by
      rw [← Finset.insert_erase hpv2, hv2e]
    have h7 : ({x0, x1, x2, x3, p, x5, x6} : Finset (Fin 7)) = Finset.univ := by
      rw [← hUniv, huEq, hv1Eq, hv2Eq]
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h | h | h | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (((h | h) | (h | h | h)) | (h | h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    obtain ⟨σ, h0s, h1s, h2s, h3s, h4s, h5s, h6s⟩ := exists_perm_of_seven h7
    refine Or.inr ⟨permCode σ C, covers_permCode σ hC, card_permCode σ C, layer_permCode σ C, ?_, ?_, ?_⟩
    · exact permCode_codeVar huF.1 fun i => by
        rw [huEq, mem_supp3, ← h0s, ← h1s]
        simp [σ.injective.eq_iff]
    · exact permCode_codeVar hv1P.1 fun i => by
        rw [hv1Eq, mem_supp28, ← h2s, ← h3s, ← h4s]
        simp [σ.injective.eq_iff]
    · exact permCode_codeVar hv2P.1 fun i => by
        rw [hv2Eq, mem_supp112, ← h4s, ← h5s, ← h6s]
        simp [σ.injective.eq_iff]
  · simp [mult, hpu, hpv1, hpv2] at hmp
  · simp [mult, hpu, hpv1, hpv2] at hmp
  · simp [mult, hpu, hpv1, hpv2] at hmp

theorem layout_0021 {C : Finset (Finset (Fin 7))}
    (hC : Covers Finset.univ C)
    (_h0 : layer C 0 = 0) (h1 : layer C 1 = 0) (h2 : layer C 2 = 2) (h3 : layer C 3 = 1) :
    ∃ C' : Finset (Finset (Fin 7)),
      Covers Finset.univ C' ∧ C'.card = C.card ∧ (∀ w, layer C' w = layer C w) ∧
      codeVar C' 3 ∧ codeVar C' 12 ∧ codeVar C' 112 := by
  classical
  obtain ⟨u1, hu1F, u2, hu2F, hune⟩ := Finset.one_lt_card.mp (by rw [h2]; omega : 1 < layer C 2)
  have hu1P := Finset.mem_filter.mp hu1F
  have hu2P := Finset.mem_filter.mp hu2F
  obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp h3
  have hvP := Finset.mem_filter.mp (hvEq ▸ Finset.mem_singleton_self v)
  have hUniv : u1 ∪ u2 ∪ v = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨c, hc, hic, hcard⟩ := hC.2 {i} (Finset.subset_univ _)
    have hlo : 1 ≤ c.card := by
      have := Finset.card_le_card hic
      simpa using this
    have hhi : c.card ≤ 3 := by simpa using hcard
    have hne1 : c.card ≠ 1 := by
      intro h1c
      have hpos : 0 < layer C 1 := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, h1c⟩⟩
      omega
    have hci : i ∈ c := hic (Finset.mem_singleton_self i)
    rcases (by omega : c.card = 2 ∨ c.card = 3) with h2c | h3c
    · have hpairEq : C.filter (fun d => d.card = 2) = {u1, u2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> assumption
        · rw [Finset.card_pair hune]
          exact le_of_eq h2
      have hcu : c ∈ ({u1, u2} : Finset (Finset (Fin 7))) :=
        hpairEq ▸ Finset.mem_filter.mpr ⟨hc, h2c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcu
      rcases hcu with rfl | rfl
      · exact Or.inl (Or.inl hci)
      · exact Or.inl (Or.inr hci)
    · have hcv : c ∈ ({v} : Finset (Finset (Fin 7))) := hvEq ▸ Finset.mem_filter.mpr ⟨hc, h3c⟩
      exact Or.inr (Finset.mem_singleton.mp hcv ▸ hci)
  obtain ⟨x0, x1, _, hu1Eq⟩ := Finset.card_eq_two.mp hu1P.2
  obtain ⟨x2, x3, _, hu2Eq⟩ := Finset.card_eq_two.mp hu2P.2
  obtain ⟨x4, x5, x6, _, _, _, hvEqS⟩ := Finset.card_eq_three.mp hvP.2
  have h7 : ({x0, x1, x2, x3, x4, x5, x6} : Finset (Fin 7)) = Finset.univ := by
    rw [← hUniv, hu1Eq, hu2Eq, hvEqS]
    ext a
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨σ, h0s, h1s, h2s, h3s, h4s, h5s, h6s⟩ := exists_perm_of_seven h7
  refine ⟨permCode σ C, covers_permCode σ hC, card_permCode σ C, layer_permCode σ C, ?_, ?_, ?_⟩
  · exact permCode_codeVar hu1P.1 fun i => by
      rw [hu1Eq, mem_supp3, ← h0s, ← h1s]
      simp [σ.injective.eq_iff]
  · exact permCode_codeVar hu2P.1 fun i => by
      rw [hu2Eq, mem_supp12, ← h2s, ← h3s]
      simp [σ.injective.eq_iff]
  · exact permCode_codeVar hvP.1 fun i => by
      rw [hvEqS, mem_supp112, ← h4s, ← h5s, ← h6s]
      simp [σ.injective.eq_iff]

theorem layout_0102 {C : Finset (Finset (Fin 7))}
    (hC : Covers Finset.univ C)
    (_h0 : layer C 0 = 0) (h1 : layer C 1 = 1) (h2 : layer C 2 = 0) (h3 : layer C 3 = 2) :
    ∃ C' : Finset (Finset (Fin 7)),
      Covers Finset.univ C' ∧ C'.card = C.card ∧ (∀ w, layer C' w = layer C w) ∧
      codeVar C' 1 ∧ codeVar C' 14 ∧ codeVar C' 112 := by
  classical
  obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp h1
  have hsP := Finset.mem_filter.mp (hsEq ▸ Finset.mem_singleton_self s)
  obtain ⟨v1, hv1F, v2, hv2F, hvne⟩ := Finset.one_lt_card.mp (by rw [h3]; omega : 1 < layer C 3)
  have hv1P := Finset.mem_filter.mp hv1F
  have hv2P := Finset.mem_filter.mp hv2F
  have hUniv : s ∪ v1 ∪ v2 = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨c, hc, hic, hcard⟩ := hC.2 {i} (Finset.subset_univ _)
    have hlo : 1 ≤ c.card := by
      have := Finset.card_le_card hic
      simpa using this
    have hhi : c.card ≤ 3 := by simpa using hcard
    have hne2 : c.card ≠ 2 := by
      intro h2c
      have hpos : 0 < layer C 2 := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, h2c⟩⟩
      omega
    have hci : i ∈ c := hic (Finset.mem_singleton_self i)
    rcases (by omega : c.card = 1 ∨ c.card = 3) with h1c | h3c
    · have hcs : c ∈ ({s} : Finset (Finset (Fin 7))) := hsEq ▸ Finset.mem_filter.mpr ⟨hc, h1c⟩
      exact Or.inl (Or.inl (Finset.mem_singleton.mp hcs ▸ hci))
    · have hpairEq : C.filter (fun d => d.card = 3) = {v1, v2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> assumption
        · rw [Finset.card_pair hvne]
          exact le_of_eq h3
      have hcv : c ∈ ({v1, v2} : Finset (Finset (Fin 7))) :=
        hpairEq ▸ Finset.mem_filter.mpr ⟨hc, h3c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcv
      rcases hcv with rfl | rfl
      · exact Or.inl (Or.inr hci)
      · exact Or.inr hci
  obtain ⟨x0, hsEqS⟩ := Finset.card_eq_one.mp hsP.2
  obtain ⟨x1, x2, x3, _, _, _, hv1Eq⟩ := Finset.card_eq_three.mp hv1P.2
  obtain ⟨x4, x5, x6, _, _, _, hv2Eq⟩ := Finset.card_eq_three.mp hv2P.2
  have h7 : ({x0, x1, x2, x3, x4, x5, x6} : Finset (Fin 7)) = Finset.univ := by
    rw [← hUniv, hsEqS, hv1Eq, hv2Eq]
    ext a
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨σ, h0s, h1s, h2s, h3s, h4s, h5s, h6s⟩ := exists_perm_of_seven h7
  refine ⟨permCode σ C, covers_permCode σ hC, card_permCode σ C, layer_permCode σ C, ?_, ?_, ?_⟩
  · exact permCode_codeVar hsP.1 fun i => by
      rw [hsEqS, mem_supp1, ← h0s]
      simp [σ.injective.eq_iff]
  · exact permCode_codeVar hv1P.1 fun i => by
      rw [hv1Eq, mem_supp14, ← h1s, ← h2s, ← h3s]
      simp [σ.injective.eq_iff]
  · exact permCode_codeVar hv2P.1 fun i => by
      rw [hv2Eq, mem_supp112, ← h4s, ← h5s, ← h6s]
      simp [σ.injective.eq_iff]

end FiniteGeometry.AsymmetricCover
