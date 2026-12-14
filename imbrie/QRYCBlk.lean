import imbrie.QRYC
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTCCls
import imbrie.QXFinal3

/-! # QRYCBlk · Y8: `BlkNeW` at a constant record (Y side, class package)

Log: `QR_YC_log.md` (section Y8). New file. A free site `s` of a kept row is a site of the row's label
(`dset` is read on `Fin L`), inside the window `I_h ⊆ ctxG` (ROWS-ALL), hence in `boxG` and in `Qu e`;
a core pivot is a recorded one (`BoxOK`), its guard `S` is a birth of the history, so `bbox ⊆ Qu e`
and `bbox` is a nonempty interval.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RP QPT2Cat QPT2Cover QXFinal3

namespace QRYCBlk

open QPBXTCCls QRYC

theorem cAll_true {L : ℕ} : ∀ τ : QPBXTC.CLEx L, QPBXTCRows.CAll (fun _ => True) τ
  | .opq _ => trivial
  | .un k _ _ _ a => by
      refine ⟨?_, cAll_true a⟩
      cases k <;> trivial
  | .word _ _ _ _ a0 _ _ _ _ as => ⟨cAll_true a0, fun k => cAll_true (as k)⟩
  | .shell _ _ _ _ _ _ a0 _ _ _ _ _ as => ⟨trivial, cAll_true a0, fun k => cAll_true (as k)⟩

theorem act_mem_range {L : ℕ} {plusAt : ℕ → Config L} {z z' : Config L} {σ : QPBXT.SInfo L} {r : KRow}
    (hr : r ∈ QPBXT.krows σ plusAt z z') {y : ℤ} (hy : y ∈ QPBXTCCert.act r) :
    0 ≤ y ∧ y ≤ (L : ℤ) - 1 := by
  obtain ⟨I, -, rfl⟩ := List.mem_map.mp hr
  unfold QPBXTCCert.act at hy
  have h := (Finset.mem_filter.mp hy).1
  simp only [QPBXT.dset] at h
  rcases Finset.mem_union.mp h with h | h <;>
  · have h1 := (Finset.mem_sdiff.mp h).1
    obtain ⟨hs, -⟩ := Finset.mem_filter.mp h1
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hs
    simp at hs
    obtain ⟨a, -, rfl⟩ := hs
    have := a.isLt
    omega

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Y8 · `BlkNeW` at a constant record.** -/
theorem blkNeW_F3g {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (G : QPBXTCCertP.DRGeoP) (k : QUY2Erase.YConsts) (pr : ClsPar)
    (zs ps : ZsO (F3g Crec P q) γ) : BlkNeW (F3g Crec P q) γ cut G k pr zs ps := by
  intro L ω j i t hf τ hτ hne v o hok
  have h := QXFinal.legal_X P.densityBound hγ
  cases o with
  | free s =>
    obtain ⟨hs, -⟩ := hok
    obtain ⟨x, hx, hxr, -⟩ := rec_row_tagged (F := F3g Crec P q) (γ := γ) (k := k)
      (cls := QPClsWin.clsW (F3g Crec P q) γ pr zs ps) hτ (List.get_mem _ v)
    obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx'
    have hrow := QPBXTCStop.rowsAll_every_of_legal h (QUTreeF3.s_le_F3g (Crec := Crec) P q γ)
      L ω j i t hf (cut L ω j i t) τ hτ p hp r hr
    obtain ⟨-, hkr⟩ := QPBXTCRows.shellRows_toL (QPBXT.plusRun (F3g Crec P q) γ ω L) (QPT2RL.actRow (F3g Crec P q) γ L ω)
      (fun _ => True) τ (cAll_true τ) p hp
    obtain ⟨z, z', hkr⟩ := hkr r hr
    subst hxr
    have hsr := act_mem_range hkr hs
    have hI := act_inIv hs
    have h1 := QPKeys.mem_boxOf (L := L) (r := reach (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) (St (F3g Crec P q) γ ω L j).k + 1)
      (J := ctxG ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).runAt γ ω L j).2 (St (F3g Crec P q) γ ω L j) i)
      (x := s) (hrow.2.1.trans hI.1) (hI.2.trans hrow.2.2) hsr.1 hsr.2
    have hmem : (s, (0 : Fin 3)) ∈ crd (QuC (key (F3g Crec P q) γ ω L j i)) := by
      apply mem_crd (a := 0)
      apply Qu_subset_QuC
      simp only [Qu, Finset.mem_Icc, key, QPT2Cover.key, QPEvents.regKey, CD.lo, CD.hi, boxG]
      omega
    exact ⟨⟨(s, 0), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  | core b =>
    obtain ⟨hpiv, -⟩ := hok
    obtain ⟨hbH, hbox⟩ := mem_piv_recC.mp (by simpa [QPBXTCCls.recY] using hpiv)
    have hq : (b.C, b.B, b.S) ∈ I1OpRun.birthsAt
        (QPT2Code.locHist (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i)) b.k :=
      List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hbH, by simp⟩, rfl⟩
    have hsub := hbox _ hq rfl
    set bx := QUBxRowsRef.bbox (F3g Crec P q) γ L b.k b.S with hbx
    have hx : (Birth.Geometry.Ival.lo (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (b.k + 1) b.S)) ∈ bx := by
      simp only [hbx, QUBxRowsRef.bbox, Birth.Geometry.Ival.sites, Finset.mem_Icc, Birth.Geometry.Ival.hi]
      omega
    have hmem := mem_crd (a := 0) (Qu_subset_QuC _ (hsub hx))
    exact ⟨⟨(_, 0), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx⟩⟩

end QRYCBlk
