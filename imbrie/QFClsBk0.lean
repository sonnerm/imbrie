import imbrie.QFClsR3S

/-! # QFClsBk0 · node facts and bridges, parts (a)-(d) (cls round 3, worker `cls-r3-bk`)

New file. Proves `NodeBDOffStmt`, `NodeActAllStmt`, `QuietOfFramesStmt`, `SeesOfKillStmt` of `QFClsR3S` verbatim. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFClsBk0

open PP PX.FH CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7 QFClsTrS

/-- (a) -/
theorem nodeBDOff : QFClsR3S.NodeBDOffStmt := by
  intro L σ c κ0 z0 z0' a0 n nums S z z' as B hBS hB y hy
  by_cases hyS : y ∈ σ.S
  · have hz : z0 y = z0' y := by
      by_contra hne
      exact hy ⟨hyS, hne⟩
    exact QFClsTrP.shellBD L {y} σ c κ0 σ.S z0 z0' a0 n nums S z z' as
      (Finset.singleton_subset_iff.2 hyS) (by intro y' hy'; rw [Finset.mem_singleton.1 hy']; exact hz)
  · have hyB : y ∉ B := fun h => hyS (hBS h)
    have h0 : QFClsPin.BlkD {y} (lEvalC a0) := by
      rw [QFClsPin.blkD_iff_entries]
      intro u v huv
      apply QPBXCarry.entry_eq_zero hB y hyB u v
      intro h
      exact huv (by intro x hx; rw [Finset.mem_singleton.1 hx]; exact h)
    exact QFClsTrP.blkD_shellHom _ _ (QFClsTrP.blkD_cmp_of h0)

/-- (b) -/
theorem nodeActAll : QFClsR3S.NodeActAllStmt := by
  intro L plusAt σ c κ0 z0 z0' a0 n nums S z z' as B hBS hB hX hne y hyS hy I hI
  have hP : QPBXW.cmp σ.S z0 z0' (lEvalC a0) ≠ 0 := by
    intro h0
    apply hne
    show QPBXMono.shellHom c _ (QPBXW.cmp σ.S z0 z0' (lEvalC a0)) = 0
    rw [h0, QFClsTrP.shellHom_zero_op]
  have hyB : y ∈ B := by
    by_contra hyB
    exact hy (QFClsRA.labels_agree_off hX hP hyS hyB)
  rw [mem_act_rowAt]
  exact ⟨QFClsB0.diffZ_of_ne _ _ _ y hy, (hB I hI y hyB).1, (hB I hI y hyB).2⟩

section Bridge2
variable (F : RuleFam) (γ : ℝ)

/-- (c) -/
theorem quietOfFrames : QFClsR3S.QuietOfFramesStmt F γ := by
  intro L ω j i σ0 c0 κ00 S00 w0 w0' n0 nums0 S1 y1 y1' as0 fs N lo hi hne hcond u hu ⟨hlo, hhi⟩
  simp only [rootActP] at hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
  have hx' : ∃ a : Fin L, (a ∈ S00 ∧ w0 a ≠ w0' a) ∧ (a : ℕ) = x := by simpa using hx
  obtain ⟨y, ⟨hyS, hyd⟩, rfl⟩ := hx'
  obtain ⟨hN, hfs⟩ := hcond y hyS hlo hhi
  have hbd := QFClsTrP.bdTransport L {y} fs N hfs hN
  exact hyd (QFClsTrP.rootPassive L {y} σ0 c0 κ00 S00 w0 w0' (plugAll fs N) n0 nums0 S1 y1 y1' as0 hne hbd
    y (Finset.mem_singleton_self y) hyS)

/-- (d) -/
theorem seesOfKill (cut : CutFam F γ) : QFClsR3S.SeesOfKillStmt F γ cut := by
  intro hRA L ω j i t hf τ hτ hne σ0 c0 κ00 S00 w0 w0' n0 nums0 S1 y1 y1' as0 fs N σ S0 z0 z0' hτs hN
    y hyS0 hyd hyS00 hfs hfoot
  have hne' : lEvalC (.shell σ0 c0 κ00 S00 w0 w0' (plugAll fs N) n0 nums0 S1 y1 y1' as0) ≠ 0 := by
    rw [← hτs]; exact hne
  have hk := QFClsTrP.killTransport L {y} fs N hfs
    (QFClsAudit2.nodeAt_kill hN (Finset.mem_singleton_self y) hyS0 hyd)
  obtain ⟨y', hy', hw⟩ := QFClsTrP.rootActive L {y} σ0 c0 κ00 S00 w0 w0' (plugAll fs N) n0 nums0 S1 y1 y1' as0
    hne' (Finset.singleton_subset_iff.2 hyS00) hk
  rw [Finset.mem_singleton.1 hy'] at hw
  have hmem : piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((y : ℕ) : ℤ) ∈
      rootActP F γ L ω j i τ := by
    rw [hτs]; exact QFClsAudit2.rootActP_of_site hyS00 hw
  refine ⟨_, ⟨((y : ℕ) : ℤ), ((y : ℕ) : ℤ), hfoot, hfoot, le_refl _, le_refl _⟩, hRA L ω j i t hf τ hτ hne hmem,
    Or.inl hmem⟩

end Bridge2

end QFClsBk0
