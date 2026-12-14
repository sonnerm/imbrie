import imbrie.I1RLDefs
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5W5
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.QUZxRost

/-! # QRS5W5Span · the leaves `PendInStmt` (A2) and `PostSpanStmt` (A1) of `QRS5W5`

New file; the frozen statements of `QRS5W5` are not changed. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS
open I1RLDefs
open QPRun QPT1Def QPT1Price QPRLT1 QUGCbStmt QUGCeZone

namespace QRS5W5

variable {L : ℕ}
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-! ## A2: `PendInStmt` -/

/-- **`PendInStmt`**: (G4) at the witness sample (`QULr.g4F_loc`), `pSupp_sub_of_g4` (P2) there, carried
to every point by the roster renaming `QUZx.sameRoster_formD`. -/
theorem ps_pendIn : PendInStmt F par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne y _hy
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨H, μ, j, hW⟩ := QUGCdCollar.rowWit_of_rowBase'' hω
  have hJ : jOf F.par e = j := jOf_eq ((hL.sched.a _).symm.trans hW.2.2.2.2.1)
  intro k hk c hc hB q hq
  have hkj : k < j + 1 := by omega
  obtain ⟨e1⟩ := QUZx.sameRoster_formD (par' := par') (r := r.1) hL (F.D L) (F.D L)
    (QPT2Moment.sample (coords e) ω) y k
  obtain ⟨q0, rfl⟩ := e1.ep.surjective q
  have hq0 := (QULe.asgPend_rIso e1 (QUZx.b_Pr F γ (QPLR.wL e ω) (ofBox e y)) c.1 q0).1 hq
  have hG := QULr.g4F_loc hL hW hkj c hc hB q0 hq0
  have iF := QULh.interF_loc (par' := par') hL hW hkj
  have hs := QULr.pSupp_sub_of_g4 (B := c.2.1) (S := c.2.2) ((QULh.a0_loc hW k c hc).2) iF.1 iF.2 hG
  change pSupp (QUSur.formD F par' γ L e r.1 (F.D L) y k) (e1.ep q0) ⊆ clip L c.2.2 ∧
    ((QUSur.formD F par' γ L e r.1 (F.D L) y k).ori (e1.ep q0)).I.Nonempty
  rw [rPSupp e1 q0, rOri e1 q0]
  exact ⟨hs, (iF.1.ival q0).2⟩

/-! ## A1: `PostSpanStmt` -/

/-- **`PostSpanStmt` (with `s ≤ 3`)**: atoms of the formal pass state are old atoms (`aSupp` through the
roster renaming `runLD ↔ fZ`, `span0 k`) or promoted short selected records (`aSupp ⊆ phys book`, anchor in
the booking by `ordAnc`; `RecSpanL2`). -/
theorem ps_postSpan (hs : ∀ ω, (F.Pr γ ω).s ≤ 3) : PostSpanStmt F par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne y hy hspan k hk
  have RR := QRS5P.rowReg hL hne hy
  have hRec := QRS5R.recSpanL2_of_rowReg RR (hs _)
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) RR.valid RR.start (decH_sorted r.1.1) RR.hA (jOf F.par e) RR.hfd RR.hck
  have hR : PX.GF.RosterSt (WT F par' γ (ofBox e y)).P (runLD F par' γ L e r.1 (F.D L) y k).Y.st :=
    (hM k hk.le).roster.st
  obtain ⟨e1⟩ := (QULe.sameRoster_run (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (ofBox e y)) (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1.1) rfl (decH_sorted r.1.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e y) 0 hL.valid)
    (QULh.minv_start hL (ofBox e y) (maskL e r.1) (ofBox e y) 0 (F.plus L)).pendGF k).1
  intro j'
  rcases j' with j | ⟨i', hi'⟩
  · obtain ⟨j0, rfl⟩ := e1.ea.surjective j
    have h : aSupp (Zf F par' γ L e r.1 y k) (Sum.inl (e1.ea j0)) =
        aSupp (runLD F par' γ L e r.1 (F.D L) y k).Y j0 := rASupp e1 j0
    rw [h]
    exact atomSpan_mono (hspan k hk.le) (Nat.mul_le_mul_left _ (le_max_left _ _)) j0
  · obtain ⟨i, rfl⟩ := e1.eo.surjective i'
    have hsel : i ∈ Weak.sel (WT F par' γ (ofBox e y)).P (runLD F par' γ L e r.1 (F.D L) y k).Y.st :=
      (QUZx.sel_rIso e1 (P := (WT F par' γ (ofBox e y)).P) (P' := (WT F par' γ (ofBox e y)).P)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ i).1 (Finset.mem_filter.1 hi').1
    have h : aSupp (Zf F par' γ L e r.1 y k) (Sum.inr ⟨e1.eo i, hi'⟩) =
        (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
          (FC.fstartY (F.Pr γ (ofBox e y)) (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1.1) k).st.part.phys
          ((QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
          (FC.fstartY (F.Pr γ (ofBox e y)) (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1.1) k).st.ord.entry (e1.eo i)).book ∪
        oSupp (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
          (FC.fstartY (F.Pr γ (ofBox e y)) (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1.1) k) (e1.eo i) := rfl
    rw [h, rOrdBook e1 i, rOSupp e1 i]
    have hsub : (runLD F par' γ L e r.1 (F.D L) y k).Y.st.part.phys
          ((runLD F par' γ L e r.1 (F.D L) y k).Y.st.ord.entry i).book ∪
        oSupp (runLD F par' γ L e r.1 (F.D L) y k).Y i ⊆
        (runLD F par' γ L e r.1 (F.D L) y k).Y.st.part.phys
          ((runLD F par' γ L e r.1 (F.D L) y k).Y.st.ord.entry i).book := by
      refine Finset.union_subset le_rfl ?_
      unfold oSupp
      exact Finset.insert_subset (hR.ordAnc i) le_rfl
    intro a ha b hb
    exact lt_of_lt_of_le (hRec k hk i hsel a (hsub ha) b (hsub hb))
      (Nat.mul_le_mul_left _ (le_max_right _ _))

end QRS5W5
