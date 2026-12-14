import imbrie.QRLEFactsBoxPad
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # QRLEFactsClos · `HLFClosStmt` at every record class

`AllClos` is about the nominal support `aSupp` (the booking and the kind of an atom, a roster datum), not about an
operator.  Hence it follows from the atom diameter (`617 a_{j+1}` at `F3g`, `QULt.allDiam_complCg`) and the pass
margin `rK j − rKm j = ⌊K_cmp a_{j+1}/2⌋ ≥ 6072 a_{j+1}`, with `BoxArith` for the earlier clocks and `0 ≤ b.S.hi`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RP QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop

/-- **The generic core.**  An atom diameter `r` at clock `j`, the pass margin `r` at clock `j` and the nesting of
the earlier pass boxes give `AllClos`. -/
theorem allClos_of_boxes {F : RuleFam} {γ : ℝ} {L : ℕ} (b : PX.FH.BirthRec) (hh : 0 ≤ b.S.hi) {Y : GState L}
    {j r : ℕ} (hj : j ≤ b.k) (hd : QLPass.AllDiam r Y)
    (h1 : rKm F γ b j + r ≤ rK F γ b j) (h2 : ∀ m < j, rKm F γ b j + r ≤ rKm F γ b m) :
    QLShell.AllClos (KmR F γ L b j) (KR F γ L b j) Y := by
  refine QLPass.allClos_of_diam hd ?_
  intro x hx y hy1 hy2
  simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hxb := hx.2.2 j le_rfl
  have hyb : y ∈ ballS L b.S (rKm F γ b j + r) :=
    ballS_grow b.S hh hxb (by exact_mod_cast hy1) (by exact_mod_cast hy2)
  have hle : ∀ m, rKm F γ b m ≤ rK F γ b m := fun m => by unfold rKm; omega
  simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hj, fun m hm => ?_, fun m hm => ?_⟩
  · rcases Nat.lt_or_ge m j with h | h
    · exact ballS_mono b.S ((h2 m h).trans (hle m)) hyb
    · obtain rfl : m = j := le_antisymm hm h
      exact ballS_mono b.S h1 hyb
  · exact ballS_mono b.S (h2 m hm) hyb

/-- **The pass margin at the family `aT`.** -/
theorem passMargin_of_aT (F : RuleFam) (γ : ℝ) (ha : (F.P γ).a = QPConstEx.aT)
    (hK : F.bp.Kcmp = 12145) (hC : F.bp.Cinv = 210) (hk0 : F.bp.k0 = 1)
    (hg : ∀ k, QUGSep.gk F.par k = 216 * QPConstEx.aT (k + 1)) (b : PX.FH.BirthRec) {j : ℕ} (hj : j ≤ b.k) :
    rKm F γ b j + 617 * QPConstEx.aT (j + 1) ≤ rK F γ b j := by
  have hpa := padArith_of_aT F γ ha hK hC hk0 hg
  have hmono : ∀ {x y : ℕ}, x ≤ y → QPConstEx.aT x ≤ QPConstEx.aT y := fun h => aT_mono_pad h
  have hpB : ∀ n, padB F γ n = 12145 * QPConstEx.aT n + (reach F.bp (F.P γ) n + 210 * QPConstEx.aT n + 3) := by
    intro n; unfold padB; rw [ha, hK, hC]
  have hr2 : ∀ n, reach F.bp (F.P γ) (n + 2) =
      reach F.bp (F.P γ) (n + 1) + (210 + 12145 + 3) * QPConstEx.aT (n + 1) := by
    intro n
    unfold reach
    rw [ha, hk0, hC, hK, Finset.sum_Ico_succ_top (by omega)]
  have hr1 : reach F.bp (F.P γ) 1 = 0 := by unfold reach; rw [hk0]; simp
  -- `padB (j+1) ≤ padB (b.k+1)`
  have hP : j + 1 ≤ b.k + 1 → padB F γ (j + 1) ≤ padB F γ (b.k + 1) := by
    intro h
    rcases Nat.lt_or_ge j b.k with h' | h'
    · have := hpa j b.k h'; omega
    · obtain rfl : j = b.k := le_antisymm hj h'; exact le_rfl
  unfold rKm
  rw [hK, ha]
  rcases j with _ | j
  · have hP1 := hP (by omega)
    have : rK F γ b 0 = padB F γ (b.k + 1) := rfl
    have e1 := hpB (0 + 1)
    have h2 := QPConstEx.aT_ge 0
    simp only [zero_add] at e1 hP1 h2 ⊢
    omega
  · have hrK : rK F γ b (j + 1) = padB F γ (b.k + 1) - padB F γ (j + 1) - QUGSep.gk F.par j := rfl
    rw [hrK, hg]
    have hP2 : padB F γ (j + 1 + 1) ≤ padB F γ (b.k + 1) := hP (by omega)
    have e1 := hpB (j + 1)
    have e2 := hpB (j + 1 + 1)
    have e3 : reach F.bp (F.P γ) (j + 1 + 1) = reach F.bp (F.P γ) (j + 1) + (210 + 12145 + 3) * QPConstEx.aT (j + 1) := hr2 j
    have e4 := hmono (show j + 1 ≤ j + 1 + 1 by omega)
    have e5 := QPConstEx.aT_ge j
    omega

/-- **`BoxArith`-form of the earlier pass boxes**: `rKm j + r ≤ rKm m` for `m < j` from the margin at `j` and
`BoxArith`. -/
theorem earlier_of_boxArith {F : RuleFam} {γ : ℝ} (hba : BoxArith F γ) (b : PX.FH.BirthRec) {j r : ℕ}
    (hj : j ≤ b.k) (h1 : rKm F γ b j + r ≤ rK F γ b j) : ∀ m < j, rKm F γ b j + r ≤ rKm F γ b m := by
  intro m hm
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have := hba b j' m (by omega) (by omega)
  have hr : rK F γ b (j' + 1) = rK F γ b (j' + 1) := rfl
  have h2 : QUGSep.gk F.par j' ≥ 0 := Nat.zero_le _
  omega

variable (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)

/-- **`HLFClosStmt` at every record class of `F3g`.** Hypotheses: `LegalRunHyp` only. -/
theorem allRec_hlfClos_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) :
    AllRec (QXFinal3.F3g Crec P q) γ cut fun L e n c => HLFClosStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep Pl hPl v bv hcore b hb hlt hsub ω' k hk
  have eH : (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ).hist =
      locHist (QXFinal3.F3g Crec P q) γ L ω j (key (QXFinal3.F3g Crec P q) γ ω L j i) :=
    QUBxRowsRef.recSt_hist _ γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh := allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep Pl hPl v bv hcore b hb hlt hsub
  have hd := QULt.allDiam_complCg (L := L) (Crec := Crec) P q (T.fp) hL hA (QIv (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω'
    (maskFn (Qu (key (QXFinal3.F3g Crec P q) γ ω L j i)) (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ)) k
  have hd' : QLPass.AllDiam (617 * QPConstEx.aT (k + 1))
      (runT (QXFinal3.F3g Crec P q) T.fp γ L ω'
        (maskFn (Qu (key (QXFinal3.F3g Crec P q) γ ω L j i)) (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ))
        (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ).hist k).Y := by
    rw [eH]; exact hd
  have e1 : (rS T (QXFinal3.F3g Crec P q) γ L (key (QXFinal3.F3g Crec P q) γ ω L j i)
      (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ) ω' k) = _ := run_mSide T _ γ L _ _ ω' k
  rw [e1]
  have h1 := passMargin_of_aT (QXFinal3.F3g Crec P q) γ rfl rfl rfl rfl (fun k => QULd.gk_parT k) b hk
  exact allClos_of_boxes b hh hk hd' h1 (earlier_of_boxArith (boxArith_F3g (Crec := Crec) P q γ) b hk h1)

end QRLE
