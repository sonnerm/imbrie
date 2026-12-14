import imbrie.RSGated

/-! # RS · batch I: output-state invariants and booking helpers (`RS_workorder.md`)

Origin and waiting-interval preservation (`rule_ocoh`, `rule_wΛ`) and booking/interval helpers
(`rsI_*`). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace PX.RS

open ImbrieModel PX.PW

variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {par : PP.RegParams} (D : Diag L)
  (gate : GateRule L) {Y : GState L} {R : PP.Reg}

theorem rsI_mem_get {α : Type*} {l : List α} {a : α} (h : a ∈ l) : ∃ n : Fin l.length, l.get n = a :=
  List.mem_iff_get.1 h

theorem rsI_sub_clip_ivOf {L : ℕ} (S : Finset (Fin L)) : S ⊆ clip L (ivOf S) := by
  intro i hi
  have h : S.Nonempty := ⟨i, hi⟩
  rw [mem_clip]
  unfold ivOf
  split
  · exact ⟨Int.ofNat_le.2 (S.min'_le i hi), Int.ofNat_le.2 (S.le_max' i hi)⟩
  · exact absurd h ‹_›

theorem rsI_ivOf_lo {L : ℕ} {S : Finset (Fin L)} (h : S.Nonempty) :
    (ivOf S).lo = ((S.min' h).val : ℤ) := by
  unfold ivOf
  split
  · rfl
  · exact absurd h ‹_›

theorem rsI_ivOf_hi {L : ℕ} {S : Finset (Fin L)} (h : S.Nonempty) :
    (ivOf S).hi = ((S.max' h).val : ℤ) := by
  unfold ivOf
  split
  · rfl
  · exact absurd h ‹_›

/-- The cells of `ℤ` meeting the interval of a booking are at most as many as its cells. -/
theorem rsI_qcount_le {L : ℕ} {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) {B : Finset (Fin X.part.n)}
    (hB : X.part.IsBooking B) :
    PP.qcount R.cells (PP.snap R.cells (ivOf (X.part.phys B))) ≤ B.card := by
  have hS := X.part.phys_nonempty hB.1
  have hSI := X.part.phys_interval hB
  unfold PP.qcount
  rw [PP.A0.q_snap hd, PP.qcountZ_eq_card R.cells hd]
  let f : Fin X.part.n → ℤ × ℤ := fun c =>
    PP.cellIdx R.cells (((X.part.cell c).min' (X.part.cell_nonempty c)).val : ℤ)
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := B) (f := f))
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  rw [Finset.mem_Icc, rsI_ivOf_lo hS, rsI_ivOf_hi hS] at hx
  have hmax := ((X.part.phys B).max' hS).isLt
  have hxL : x.toNat < L := by omega
  let i : Fin L := ⟨x.toNat, hxL⟩
  have hxi : x = (i.val : ℤ) := by
    show x = ((x.toNat : ℕ) : ℤ)
    omega
  have hiS : i ∈ X.part.phys B := by
    refine hSI _ _ i ((X.part.phys B).min'_mem hS) ((X.part.phys B).max'_mem hS) ?_ ?_
    · show ((X.part.phys B).min' hS).val ≤ x.toNat
      omega
    · show x.toNat ≤ ((X.part.phys B).max' hS).val
      omega
  have hc : X.part.cellOf i ∈ B := X.part.mem_phys.1 hiS
  refine Finset.mem_image.2 ⟨_, hc, ?_⟩
  obtain ⟨r, hr, hreq⟩ : ∃ r, r ∈ X.part.cell (X.part.cellOf i) ∧
      f (X.part.cellOf i) = PP.cellIdx R.cells (r.val : ℤ) :=
    ⟨_, Finset.min'_mem _ _, rfl⟩
  have hi := X.part.mem_cellOf i
  rw [hreq, hxi]
  cases hfl : X.isPart (X.part.cellOf i)
  · obtain ⟨i', hi', _⟩ := hP.free _ hfl
    rw [hi', Finset.mem_singleton] at hr hi
    rw [hr, hi]
  · obtain ⟨d, hdm, hdc⟩ := hP.stored _ hfl
    rw [hdc, mem_clip] at hr hi
    rw [PP.A0.cellIdx_of_mem hd hdm hr, PP.A0.cellIdx_of_mem hd hdm hi]

section Step
variable (hS : Sched P par) (hI : InterWF P ω o (gpass P Y).inter)
  (hp : PendInter P (gpass P Y)) (hR : RInv par Y R)
include hS hI hp hR

/-- I-3. Origins of the output: a live origin was live and not retired; its register origin lies
in no committed `C`, so it is unchanged (B-5, H-3). -/
theorem rule_ocoh : OCoh (ruleData P par D gate Y R).out.geo (reg' P par gate Y R) := by
  have hF := rule_facts gate hS hI hR
  intro o' hl hnz
  dsimp only [GData.out, ruleData, geoView] at hl hnz ⊢
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hl
  obtain ⟨hne, e, he, helive, henz, hI'⟩ := gpass_ocoh gate hS hI hp hR o' hl.1 hnz
  refine ⟨hne, e, ?_, helive, henz, hI'⟩
  refine gen_origins (cfg par Y.st.k) (oracle P gate Y R) R e he ?_
  intro b hb hsub
  have hCB := clip_mono (L := L) (hF.sub b hb).1
  obtain ⟨n, rfl⟩ := rsI_mem_get hb
  have hIC : ((gpass P Y).geo.origin o').I ⊆ clip L ((bs P par gate Y R).get n).1 :=
    hI' ▸ clip_mono hsub
  have hneB : (clip L ((bs P par gate Y R).get n).2.1).Nonempty := (hne.mono hIC).mono hCB
  have hret : ret P par gate Y R o' = true := by
    unfold ret
    exact decide_eq_true ⟨hl.1, ⟨n, hneB⟩, hIC⟩
  rw [hret] at hl
  exact absurd hl.2 (by simp)

/-- I-4. Waiting intervals after the step meet `Λ` (B-4; a seed interval contains `I(B_g)`). -/
theorem rule_wΛ : WΛ L (reg' P par gate Y R) := by
  intro w hw
  rcases gen_waiting (cfg par Y.st.k) (oracle P gate Y R) R w hw with ⟨w0, hw0, hsub⟩ |
      ⟨s, hs, _, hsub⟩
  · exact (hR.wait w0 hw0).mono (clip_mono hsub)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    have hi' : i ∈ Weak.sel P Y.st := Finset.mem_toList.1 hi
    have hne : (Y.st.part.phys (Weak.base Y.st i)).Nonempty :=
      (hp.p2.ival (.inr (.inl ⟨i, hi'⟩))).2
    have hsnap := (PP.unionOfCells_snap R.cells (regInv_cells_disjoint hR.reg)
      (ivOf (Y.st.part.phys (Weak.base Y.st i)))).2
    exact ((hne.mono (rsI_sub_clip_ivOf _)).mono (clip_mono hsnap)).mono (clip_mono hsub)

end Step

end PX.RS
