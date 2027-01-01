import FiniteGeometry.AsymmetricCoverEdge
import FiniteGeometry.AsymmetricCoverUnsat

namespace FiniteGeometry.AsymmetricCover

private theorem isProfile_of_layer_eq {C C' : Finset (Finset (Fin 7))}
    {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (hl : ∀ w, layer C' w = layer C w)
    (hP : IsProfile C a0 a1 a2 a3 a4 a5 a6) :
    IsProfile C' a0 a1 a2 a3 a4 a5 a6 := by
  rcases hP with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨(hl 0).trans h0, (hl 1).trans h1, (hl 2).trans h2,
         (hl 3).trans h3, (hl 4).trans h4, (hl 5).trans h5, (hl 6).trans h6⟩

private theorem elim_0012 {C : Finset (Finset (Fin 7))} {a4 a5 a6 : ℕ}
    (hC : Covers Finset.univ C)
    (hP : IsProfile C 0 0 1 2 a4 a5 a6)
    (hL0 : ∀ C' : Finset (Finset (Fin 7)), Covers Finset.univ C' →
      IsProfile C' 0 0 1 2 a4 a5 a6 →
      codeVar C' 3 → codeVar C' 14 → codeVar C' 112 → False)
    (hL1 : ∀ C' : Finset (Finset (Fin 7)), Covers Finset.univ C' →
      IsProfile C' 0 0 1 2 a4 a5 a6 →
      codeVar C' 3 → codeVar C' 28 → codeVar C' 112 → False) : False := by
  have hP0 := hP
  obtain ⟨h0, h1, h2, h3, _, _, _⟩ := hP0
  rcases layout_0012 hC h0 h1 h2 h3 with
    ⟨C', hC', _, hl, hw3, hw14, hw112⟩ | ⟨C', hC', _, hl, hw3, hw28, hw112⟩
  · exact hL0 C' hC' (isProfile_of_layer_eq hl hP) hw3 hw14 hw112
  · exact hL1 C' hC' (isProfile_of_layer_eq hl hP) hw3 hw28 hw112

private theorem elim_0021 {C : Finset (Finset (Fin 7))} {a4 a5 a6 : ℕ}
    (hC : Covers Finset.univ C)
    (hP : IsProfile C 0 0 2 1 a4 a5 a6)
    (hL0 : ∀ C' : Finset (Finset (Fin 7)), Covers Finset.univ C' →
      IsProfile C' 0 0 2 1 a4 a5 a6 →
      codeVar C' 3 → codeVar C' 12 → codeVar C' 112 → False) : False := by
  have hP0 := hP
  obtain ⟨h0, h1, h2, h3, _, _, _⟩ := hP0
  rcases layout_0021 hC h0 h1 h2 h3 with ⟨C', hC', _, hl, hw3, hw12, hw112⟩
  exact hL0 C' hC' (isProfile_of_layer_eq hl hP) hw3 hw12 hw112

private theorem elim_0102 {C : Finset (Finset (Fin 7))} {a4 a5 a6 : ℕ}
    (hC : Covers Finset.univ C)
    (hP : IsProfile C 0 1 0 2 a4 a5 a6)
    (hL0 : ∀ C' : Finset (Finset (Fin 7)), Covers Finset.univ C' →
      IsProfile C' 0 1 0 2 a4 a5 a6 →
      codeVar C' 1 → codeVar C' 14 → codeVar C' 112 → False) : False := by
  have hP0 := hP
  obtain ⟨h0, h1, h2, h3, _, _, _⟩ := hP0
  rcases layout_0102 hC h0 h1 h2 h3 with ⟨C', hC', _, hl, hw1, hw14, hw112⟩
  exact hL0 C' hC' (isProfile_of_layer_eq hl hP) hw1 hw14 hw112

private theorem elim_edge {C : Finset (Finset (Fin 7))} {a0 a1 a2 a5 a6 : ℕ}
    (hC : Covers Finset.univ C)
    (hP : IsProfile C a0 a1 a2 3 2 a5 a6) (ha2 : a2 ≤ 1) : False := by
  obtain ⟨_, _, h2, h3, h4, _, _⟩ := hP
  exact no_cover_edge_lemma hC (h2.le.trans ha2) h3 h4

theorem profile_cases_13 {C : Finset (Finset (Fin 7))}
    (hC : Covers Finset.univ C) (hlt : C.card < 14) : False := by
  rcases classify_profile_fin7 hC hlt with ⟨_, _, hprof⟩
  rcases hprof with
    h00 | h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 |
    h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 |
    h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 |
    h30 | h31 | h32 | h33 | h34 | h35 | h36
  · exact elim_0012 hC h00 (@unsat_P00L0) (@unsat_P00L1)
  · exact elim_0012 hC h01 (@unsat_P01L0) (@unsat_P01L1)
  · exact elim_0012 hC h02 (@unsat_P02L0) (@unsat_P02L1)
  · exact unsat_P03Base hC h03
  · exact unsat_P04Base hC h04
  · exact unsat_P05Base hC h05
  · exact unsat_P06Base hC h06
  · exact elim_edge hC h07 (Nat.le_refl 1)
  · exact elim_edge hC h08 (Nat.le_refl 1)
  · exact elim_edge hC h09 (Nat.le_refl 1)
  · exact unsat_P10OptW6 hC h10
  · exact unsat_P11OptW6 hC h11
  · exact unsat_P12OptW6 hC h12
  · exact unsat_P13OptW6 hC h13
  · exact elim_0021 hC h14 (@unsat_P14L0)
  · exact elim_0021 hC h15 (@unsat_P15L0)
  · exact elim_0021 hC h16 (@unsat_P16L0)
  · exact unsat_P17Base hC h17
  · exact unsat_P18Base hC h18
  · exact unsat_P19Base hC h19
  · exact unsat_P20Base hC h20
  · exact unsat_P21OptW6 hC h21
  · exact elim_0102 hC h22 (@unsat_P22L0)
  · exact elim_0102 hC h23 (@unsat_P23L0)
  · exact elim_0102 hC h24 (@unsat_P24L0)
  · exact unsat_P25Base hC h25
  · exact unsat_P26Base hC h26
  · exact unsat_P27Base hC h27
  · exact unsat_P28Base hC h28
  · exact elim_edge hC h29 (Nat.zero_le 1)
  · exact elim_edge hC h30 (Nat.zero_le 1)
  · exact elim_edge hC h31 (Nat.zero_le 1)
  · exact unsat_P32OptW6 hC h32
  · exact unsat_P33OptW6 hC h33
  · exact elim_edge hC h34 (Nat.zero_le 1)
  · exact elim_edge hC h35 (Nat.zero_le 1)
  · exact unsat_P36OptW6 hC h36

theorem lower7_fin7 {C : Finset (Finset (Fin 7))} (hC : Covers Finset.univ C) :
    14 ≤ C.card := by
  by_contra hlt
  exact profile_cases_13 hC (Nat.lt_of_not_ge hlt)

theorem lower7_exact {ι : Type*} [DecidableEq ι]
    {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card = 7) (hC : Covers A C) :
    14 ≤ C.card := by
  obtain ⟨C', hC', hcard⟩ := covers_fin7_of_card_eq hA hC
  rw [← hcard]
  exact lower7_fin7 hC'

theorem minimum7 :
    (∃ C : Finset (Finset (Fin 7)), Covers Finset.univ C ∧ C.card = 14) ∧
    (∀ C : Finset (Finset (Fin 7)), Covers Finset.univ C → 14 ≤ C.card) :=
  ⟨upper7, fun _ h => lower7_fin7 h⟩

theorem lower8_exact {ι : Type*} [DecidableEq ι]
    {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card = 8) (hC : Covers A C) :
    22 ≤ C.card :=
  lower8_from7 hA hC (fun _ hB _ hD => lower7_exact hB hD)

theorem lower9_exact {ι : Type*} [DecidableEq ι]
    {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card = 9) (hC : Covers A C) :
    35 ≤ C.card :=
  lower9_from7 hA hC (fun _ hB _ hD => lower7_exact hB hD)

theorem lower9_from8 {ι : Type*} [DecidableEq ι]
    {A : Finset ι} {C : Finset (Finset ι)} (hA : A.card = 9) (hC : Covers A C)
    (h8 : ∀ B : Finset ι, B.card = 8 → ∀ D, Covers B D → 23 ≤ D.card) :
    36 ≤ C.card :=
  lower9_conditional hA hC h8 (fun _ hB _ hD => lower7_exact hB hD)

end FiniteGeometry.AsymmetricCover
