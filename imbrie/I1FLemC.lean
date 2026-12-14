import imbrie.I1FBirth
import imbrie.I1FSplit
import imbrie.I1FFam
import imbrie.I1FRun

/-!
# I1FLemC: W11 (Lemma C: block form) for every run of the interface

Source: `imbrie/i1_structure.md` (IS) §2 W11 (c) (l.80–86), proof 4.1–4.4; `formal_run.md` (FR)
5.3 Lemma C. Interface: `I1FRun.Run` (log `imbrie/I1F_log.md` §1).

* `inv_run`: the invariant `𝔍` = (I0)–(I3) of IS 4.4 holds along every run: the prefix (`init`),
  every constructor of the weak pass (the reference and the cores do not change), a promotion
  (claims (α), (β), (δ) for the split, `I1FSplit`), a birth (`I1FBirth`).
* Headline: `w11c` (block form, gate).

What is lost against IS: "non-collapsed" is `χ ≠ 0` (IS: `χ > 0`; the same when `ϑ ≥ 0`); on a
collapsed core the commutant is taken with its `Z_j` (IS: `X = τ_P(X)`), which only weakens the
hypothesis of Lemma Dec; the contexts of a block form are characterised as rank-one projectors in
the bicommutant of the units of `S ∖ B` (IS: "on the non-collapsed controls their conditional
eigenprojectors, on the collapsed ones any orthonormal basis"; here the `Z` basis on collapsed
controls); (d) (J9′) and (e) are not in scope.
-/

set_option autoImplicit false

noncomputable section

namespace I1FLemC

open MBL I1FRun I1FFam I1FBirth

variable {L : ℕ}

/-! ## The invariant along a run -/

theorem cores_init (bs : List (ℝ × Finset (Fin L))) :
    cores (⟨bs.map (fun x => Item.atom ⟨bareVal x.1 x.2, x.2, true, 0⟩), ∅, ∅, 1⟩ : St L) = [] := by
  simp [cores, List.filterMap_map, Item.core?]

theorem atoms_init (bs : List (ℝ × Finset (Fin L))) :
    atoms (⟨bs.map (fun x => Item.atom ⟨bareVal x.1 x.2, x.2, true, 0⟩), ∅, ∅, 1⟩ : St L) =
      bs.map (fun x => ⟨bareVal x.1 x.2, x.2, true, 0⟩) := by
  simp [atoms, List.filterMap_map, Item.atom?, Function.comp_def]

theorem inv_init (par : Params) (bs : List (ℝ × Finset (Fin L))) :
    Inv par (⟨bs.map (fun x => Item.atom ⟨bareVal x.1 x.2, x.2, true, 0⟩), ∅, ∅, 1⟩ : St L) := by
  have hc := cores_init bs
  have ha := atoms_init bs
  have hnc : ∀ P, P ∉ cores (⟨bs.map (fun x => Item.atom ⟨bareVal x.1 x.2, x.2, true, 0⟩), ∅, ∅, 1⟩ :
      St L) := fun P hP => by rw [hc] at hP; exact List.not_mem_nil hP
  have hfree : ∀ i : Fin L, i ∈ free (⟨bs.map (fun x => Item.atom ⟨bareVal x.1 x.2, x.2, true, 0⟩),
      ∅, ∅, 1⟩ : St L) := by
    intro i
    simp [free, hc]
  have hmem : ∀ a ∈ atoms (⟨bs.map (fun x => Item.atom ⟨bareVal x.1 x.2, x.2, true, 0⟩), ∅, ∅, 1⟩ :
      St L), ∃ x ∈ bs, a = ⟨bareVal x.1 x.2, x.2, true, 0⟩ := by
    intro a h
    rw [ha, List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, hx, rfl⟩
  refine ⟨?_, fun P hP => absurd hP (hnc P), fun P hP => absurd hP (hnc P),
    fun P hP => absurd hP (hnc P), fun P hP => absurd hP (hnc P), fun P hP => absurd hP (hnc P),
    fun P hP => absurd hP (hnc P), ?_, ?_, ?_, fun P hP => absurd hP (hnc P),
    fun P hP => absurd hP (hnc P), fun P hP => absurd hP (hnc P), ?_,
    fun _ _ P hP => absurd hP (hnc P), fun _ _ P hP => absurd hP (hnc P), ?_,
    fun P hP => absurd hP (hnc P)⟩
  · rw [hc]
    exact List.Pairwise.nil
  · intro a h
    obtain ⟨x, -, rfl⟩ := hmem a h
    exact bareVal_herm _ _
  · intro a h
    obtain ⟨x, -, rfl⟩ := hmem a h
    exact (I1FEmbZ.loc_zprod _).smul _
  · intro a h _
    obtain ⟨x, -, rfl⟩ := hmem a h
    exact ⟨⟨x.1, rfl⟩, fun i _ => hfree i⟩
  · intro a h i _
    obtain ⟨x, -, rfl⟩ := hmem a h
    exact ((I1FEmbZ.commute_Zs_zprod _ i).symm).smul_left _
  · refine List.pairwise_of_forall_mem_list fun x _ y hy a P _ hyP => ?_
    rw [List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact absurd hyP (by simp)

/-- The invariant depends on the reference only. -/
theorem inv_of_ref_eq {par : Params} {s s' : St L} (hI : Inv par s) (h : s'.ref = s.ref) :
    Inv par s' := by
  have hc : cores s' = cores s := by simp only [cores, h]
  have ha : atoms s' = atoms s := by simp only [atoms, h]
  have hf : free s' = free s := by simp only [free, hc]
  have hbc : ∀ n E, Bicomm s n E → Bicomm s' n E := fun n E hE =>
    bicomm_congr (fun i _ => by rw [hf]) (fun P _ => by rw [hc]) hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [hc]) <;> (try rw [ha]) <;> (try rw [hf])
  · exact hI.geo
  · exact hI.sub
  · exact hI.ne
  · exact hI.g_pos
  · exact hI.gate
  · exact hI.K_herm
  · exact hI.K_loc
  · exact hI.a_herm
  · exact hI.a_loc
  · exact hI.a_bare
  · exact hI.KK
  · exact hI.Ktriv
  · exact hI.KZ
  · exact hI.aZ
  · exact hI.aK
  · exact hI.acol
  · rw [h]
    exact hI.aold
  · intro P hP
    obtain ⟨bf, hb1, hb2⟩ := hI.blk P hP
    exact ⟨bf, fun y => hbc _ _ (hb1 y), hb2⟩

/-- **The invariant after a promotion** (IS 4.4, "Split": claims (α), (β), (δ), Lemma T-sup). -/
theorem inv_promote {par : Params} {s : St L} (hI : Inv par s) (hH : HermInv s) {W : Op L}
    (hW : W ∈ s.recs) {X : Finset (Fin L)} (hX : I1FTens.Loc X W)
    (hcell : ∀ P ∈ cores s, P.S ⊆ X ∨ Disjoint P.S X) (tag : ℕ) :
    Inv par { s with ref := s.ref ++ [Item.atom ⟨Tmap par s W, X, false, tag⟩] } := by
  have hc := cores_append_atom s ⟨Tmap par s W, X, false, tag⟩
  have ha := atoms_append_atom s ⟨Tmap par s W, X, false, tag⟩
  have hf : free { s with ref := s.ref ++ [Item.atom ⟨Tmap par s W, X, false, tag⟩] } = free s := by
    simp only [free, hc]
  obtain ⟨hα, hβ, hδ⟩ := I1FSplit.Tmap_claims hI W
  have hmem : ∀ a ∈ atoms { s with ref := s.ref ++ [Item.atom ⟨Tmap par s W, X, false, tag⟩] },
      a ∈ atoms s ∨ a = ⟨Tmap par s W, X, false, tag⟩ := by
    intro a h
    rw [ha, List.mem_append, List.mem_singleton] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [hc]) <;> (try rw [hf])
  · exact hI.geo
  · exact hI.sub
  · exact hI.ne
  · exact hI.g_pos
  · exact hI.gate
  · exact hI.K_herm
  · exact hI.K_loc
  · intro a h
    rcases hmem a h with h | rfl
    · exact hI.a_herm a h
    · exact Tmap_herm par s (hH.recs W hW)
  · intro a h
    rcases hmem a h with h | rfl
    · exact hI.a_loc a h
    · exact I1FSplit.Tmap_loc hI hcell hX
  · intro a h hbare
    rcases hmem a h with h | rfl
    · exact hI.a_bare a h hbare
    · exact absurd hbare Bool.false_ne_true
  · exact hI.KK
  · exact hI.Ktriv
  · exact hI.KZ
  · intro a h i hi
    rcases hmem a h with h | rfl
    · exact hI.aZ a h i hi
    · exact hα i hi
  · intro a h P hP
    rcases hmem a h with h | rfl
    · exact hI.aK a h P hP
    · exact hβ P hP
  · intro a h P hP hχ
    rcases hmem a h with h | rfl
    · exact hI.acol a h P hP hχ
    · exact hδ P hP hχ
  · show (s.ref ++ [Item.atom ⟨Tmap par s W, X, false, tag⟩]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨hI.aold, List.pairwise_singleton _ _, fun x _ y hy a P _ hyP => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact absurd hyP (by simp)
  · intro P hP
    obtain ⟨bf, hb1, hb2⟩ := hI.blk P hP
    refine ⟨bf, fun y => bicomm_congr (fun i _ => by rw [hf]) (fun P0 _ => by rw [hc]) (hb1 y), hb2⟩

/-- **The invariant `𝔍` holds along every run** (IS 4.4). -/
theorem inv_run {par : Params} {s : St L} (h : Run par s) : Inv par s := by
  induction h with
  | init bs => exact inv_init par bs
  | letter _ _ _ ih => exact inv_of_ref_eq ih rfl
  | inverse _ _ _ ih => exact inv_of_ref_eq ih rfl
  | switch _ _ _ ih => exact inv_of_ref_eq ih rfl
  | word _ _ _ _ ih => exact inv_of_ref_eq ih rfl
  | split _ _ ih => exact inv_of_ref_eq ih rfl
  | shell _ _ ih => exact inv_of_ref_eq ih rfl
  | cap _ _ _ ih => exact inv_of_ref_eq ih rfl
  | gsum _ _ _ ih => exact inv_of_ref_eq ih rfl
  | resid _ _ _ ih => exact inv_of_ref_eq ih rfl
  | rot _ _ ih => exact inv_of_ref_eq ih rfl
  | promote h hW X hX hcell tag ih => exact inv_promote ih (hermInv_run h) hW hX hcell tag
  | birth h b hb ih => exact inv_birth ih (hermInv_run h) hb

/-! ## W11 -/

/-- **W11 (c) (block form; IS §2 l.80–86).** Along every run, for every current core `B`: `K_B` is
Hermitian and supported on `S_B`; it commutes with the `Z` of every free site and with the table of
every core inside `S_B ∖ B`, and acts trivially on the collapsed ones; it has a block form
`K_B = Σ_y K^{(y)} ⊗ E_y` over `(B, S_B ∖ B)` whose contexts are functions of the units of
`S_B ∖ B`, with every gap of every block `> g_B` if `χ_B ≠ 0`; and `χ_B` is the gate of every
block form. -/
theorem w11c {par : Params} {s : St L} (h : Run par s) {P : Core L} (hP : P ∈ cores s) :
    P.K.IsHermitian ∧ I1FTens.Loc P.S P.K ∧ (∀ i ∈ free s, Commute P.K (I1FTens.Zs i)) ∧
      (∀ P' ∈ cores s, P'.B ⊆ P.S \ P.B → Commute P.K P'.K ∧ (P'.χ = 0 → I1FTens.Loc P'.Bᶜ P.K)) ∧
      (∃ bf : BlockForm P.B (P.S \ P.B) P.K, (∀ y, Bicomm s (P.S \ P.B) (bf.E y)) ∧
        (P.χ ≠ 0 → ∀ y a a', a ≠ a' → P.g < |bf.lam y a - bf.lam y a'|)) ∧
      (∀ bf : BlockForm P.B (P.S \ P.B) P.K,
        P.χ = par.ϑ (I1Gate.gateSum (pGate P.B (P.S \ P.B)) P.g bf.lam)) := by
  have hI := inv_run h
  refine ⟨hI.K_herm P hP, hI.K_loc P hP, hI.KZ P hP, fun P' hP' hin => ?_, hI.blk P hP,
    hI.gate P hP⟩
  have hne : P' ≠ P := by
    rintro rfl
    obtain ⟨x, hx⟩ := hI.ne P' hP'
    exact (Finset.mem_sdiff.mp (hin hx)).2 hx
  exact ⟨hI.KK P hP P' hP', fun hχ => hI.Ktriv P' hP' P hP hne (Or.inl hχ)⟩

end I1FLemC
