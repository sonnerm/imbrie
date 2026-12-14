import imbrie.QUZkOp
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QPConstExGeom
import imbrie.QPRLT1
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIOpZ · the zone form of the FORMAL-run operator clause at `F3g` (`QUZi.opInF_zone_F3B` ported)

QA workflow, Type I input, worker W6-op, Task B1.  Log: `imbrie/QF_TYI_Op_log.md`.  New file; nothing existing is
edited.

`opInF_zone_F3Bg` is `QUZi.opInF_zone_F3B` (`QUZkOp.lean`) with `F3 P q` replaced by `F3g Crec P q`, following
`QUZi.opInLoc_zone_F3Bg` (same file, QRPC section): the F3g siblings `QUZi.ivmidZ_F3Bg`, `QUZi.asgMR_gg`,
`QUZi.zf_loc_gg`, `QUFinP.KmBg` replace `ivmidZ_F3B`, `asgMR_g`, `zf_loc_g`, `KmB`.  Hypotheses as at `F3`: a row
witness on positive volume, `833 ≤ c_p ≤ 4000`, `r0 ≤ 481`, `γ` in range, clock `k < j + 1`; no point (the formal
run is read at the witness sample `QPLR.wL e ω`), no principal, no tests. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFTyIOpZ

open ImbrieModel PX.RS I1OpRun I1OpStep QPT1Price QPRLT1 QPConstEx QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {L : ℕ}
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`opIn` on the local FORMAL run after the pass at the witness sample, zone form** (`F3g`/`gdB`):
`QUZi.opInF_zone_F3B` at `F3g Crec`. -/
theorem opInF_zone_F3Bg (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {k : ℕ}
    (hk : k < j + 1) :
    QUSv.ZInv (QUFinP.KmBg Crec P q cp r0 L e j k)
        (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω))
          (QUZi.fZL (F3g Crec P q) par' γ L e r ω k)).st ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k))
      (i : (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (QUZi.fZL (F3g Crec P q) par' γ L e r ω k)).st.aIdx),
      AsgAtom (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (QUZi.fZL (F3g Crec P q) par' γ L e r ω k)) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ (QUFinP.KmBg Crec P q cp r0 L e j k)ᶜ)
        ((I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω))
          (QUZi.fZL (F3g Crec P q) par' γ L e r ω k)).st.atom i).op) ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k)), clip L (I1VCompose.tS τ) ⊆ QUFinP.KmBg Crec P q cp r0 L e j k →
      ∀ (i : (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (QUZi.fZL (F3g Crec P q) par' γ L e r ω k)).st.aIdx),
      AsgAtom (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (QUZi.fZL (F3g Crec P q) par' γ L e r ω k)) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω))
          (QUZi.fZL (F3g Crec P q) par' γ L e r ω k)).st.atom i).op) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hI := QUZi.ivmidZ_F3Bg P q hγ hW hL0 hcp hcp' hr0
  have hasg : ∀ k' < j + 1, QULh.AsgMR ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QUZi.fZL (F3g Crec P q) par' γ L e r ω k'))
      (birthsAt (decH r.1) k') (QUZi.KmGg Crec P q QULq.gdB cp r0 L e j k') := fun k' hk' =>
    QUZi.asgMR_gg P q QULq.gdB hL hW hk'
      (fun x hx y h1 h2 => by
        have hp : 762 * aT (k' + 1) ≤ QULd.pF cp k' := Nat.mul_le_mul_right _ (by omega)
        exact QULk.reachMargin r0 _ _ _ L e j k' x hx y (by omega) (by omega))
      (hI.2.2.2.1 k' hk')
  have hz := ((QUZi.zf_loc_gg P q QULq.gdB hL hW hL0 hcp (N := j + 1) le_rfl hasg).2 k hk).s
  have gs := QUSv.GuardSepZ.of_asgMR (hasg k hk)
    (QUGCdReg.reg_runLD hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
  exact ⟨hz, fun τ i hi => QUZi.opIn_zone_out hz gs τ i hi,
    fun τ hS i hi => QUZi.opIn_zone_in hz gs τ hS i hi⟩

end QFTyIOpZ
