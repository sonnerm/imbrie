import imbrie.QPCodexFootRoot
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QXFinal3
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCStopTransfer

/-! # M8. Pivot boxes on the actual F3 run -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXTCStop QUY2Erase QPBXTCCls QPClsWin QXFinal3

namespace QPCodex

/-- After paying for the birth box, one further step of the reach pays for
the guard length. The common site can be anywhere in the guard. -/
private theorem guard_add_pad {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {k j n : ℕ}
    (hkj : k + 2 ≤ j) (hn : n ≤ 216 * QPConstEx.aT (k + 1)) :
    let F := F3 P q
    let A := F.P γ
    n + (F.bp.Kcmp * A.a (k + 1) + (reach F.bp A (k + 1) + F.bp.Cinv * A.a (k + 1) + 3)) ≤
      reach F.bp A (j + 1) + 1 := by
  let F := F3 P q
  let A := F.P γ
  have hk : F.bp.k0 ≤ k + 1 := by change 1 ≤ k + 1; omega
  have ha : 1 ≤ A.a (k + 1) := by
    change 1 ≤ QPConstEx.aT (k + 1)
    exact le_trans (by decide : 1 ≤ 40) (QPConstEx.aT_ge k)
  have hpad := QUBxRowsSrc.pad_le_reach F.bp A (k := k) (j := k + 1) hk ha le_rfl
  have hn' : n ≤ (F.bp.Cinv + F.bp.Kcmp + 3) * A.a (k + 2) := by
    change n ≤ (210 + 12145 + 3) * QPConstEx.aT (k + 2)
    have hm : QPConstEx.aT (k + 1) ≤ QPConstEx.aT (k + 2) := QPConstEx.aT_strictMono.monotone (by omega)
    omega
  have hs : reach F.bp A (k + 2 + 1) =
      reach F.bp A (k + 2) + (F.bp.Cinv + F.bp.Kcmp + 3) * A.a (k + 2) := by
    unfold reach
    rw [Finset.sum_Ico_succ_top (show F.bp.k0 ≤ k + 2 by omega)]
  have hm : reach F.bp A (k + 2 + 1) ≤ reach F.bp A (j + 1) := by
    unfold reach
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
      (fun _ _ _ => Nat.zero_le _)
  change n + (F.bp.Kcmp * A.a (k + 1) + (reach F.bp A (k + 1) + F.bp.Cinv * A.a (k + 1) + 3)) ≤ reach F.bp A (j + 1) + 1
  change _ ≤ reach F.bp A (k + 2) + 1 at hpad
  omega

/-- If the padded endpoints nest, clipping preserves containment for a local
birth. The last premise accounts for the singleton convention of a clipped interval. -/
private theorem clipped_boxes_sub {S J : PP.Iv} {r R L : ℕ}
    (hl : J.lo - R ≤ S.lo - r) (hh : S.hi + r ≤ J.hi + R)
    (hmeet : S.lo ≤ (boxOf 0 L J R).hi) :
    (boxOf 0 L S r).sites ⊆ (boxOf 0 L J R).sites := by
  intro x hx
  simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc] at hx ⊢
  rw [QPKeys.boxOf_lo, QPKeys.boxOf_hi] at hx ⊢
  rw [QPKeys.boxOf_hi] at hmeet
  omega

/-- A birth two clocks before the root (or earlier) is box-admissible
whenever its quantum interval meets the root context. Includes all other
local births with the same clock and quantum interval. -/
theorem boxOK_of_earlier_meeting {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {L j : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω)
    {i : (St (F3 P q) γ ω L j).ord.idx} {b : PX.FH.BirthRec} (hk : b.k + 2 ≤ j)
    (hm : b.B.Meets (ctxG ((F3 P q).Pr γ ω) ((F3 P q).runAt γ ω L j).2
      (St (F3 P q) γ ω L j) i)) :
    QUBxRowsRef.BoxOK (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) b := by
  let F := F3 P q
  let J := ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i
  let R := reach F.bp (F.P γ) (j + 1) + 1
  let r := F.bp.Kcmp * (F.P γ).a (b.k + 1) +
    (reach F.bp (F.P γ) (b.k + 1) + F.bp.Cinv * (F.P γ).a (b.k + 1) + 3)
  intro v hv hB
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hv
  change β.B = b.B at hB
  obtain ⟨_, _, hBS, hmeet, hlen⟩ := QPBX.rec_facts (QXFinal.legal_X P.densityBound hγ)
    hω L j (key F γ ω L j i) β hβ
  have hg := QPBX.gG_le F.par β.k
  change (QPBX.gG F.par β.k : ℝ) ≤ 216 * (QPConstEx.aT (β.k + 1) : ℝ) at hg
  have hlen' : β.S.len ≤ 216 * QPConstEx.aT (b.k + 1) := by
    rw [← hβk]
    exact_mod_cast ((Nat.cast_le (α := ℝ)).mpr hlen).trans hg
  have hsum : β.S.len + r ≤ R := guard_add_pad (P := P) (q := q) (γ := γ) hk hlen'
  have hBm : β.B.Meets J := by rw [hB]; exact hm
  have htouch : β.S.Meets J := ⟨hBS.1.trans hBm.1, hBm.2.trans hBS.2⟩
  have hlength : β.S.hi - β.S.lo + 1 ≤ (β.S.len : ℤ) := by unfold PP.Iv.len; omega
  have hsize : (β.S.len : ℤ) + r ≤ (R : ℤ) := by exact_mod_cast hsum
  have hbox : boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i = boxOf 0 L J R := by
    unfold boxG
    rw [QUBxRowsSrc.St_clock]
    rfl
  rw [QUBxRowsSrc.Qu_key, hbox]
  change (boxOf 0 L β.S r).sites ⊆ _
  apply clipped_boxes_sub
  · have := htouch.2; omega
  · have := htouch.1; omega
  · have hm' := hmeet.1
    change β.S.lo ≤ max ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1)
      ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).hi) at hm'
    rw [hbox] at hm'
    have hle : (boxOf 0 L J R).lo ≤ (boxOf 0 L J R).hi := by
      unfold Birth.Geometry.Ival.hi; omega
    omega

/-- The box-admissibility input used by class completeness, for every cut and
both endpoint components, throughout the F3 range. -/
theorem pivBoxW_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    (cut : CutFam (F3 P q) γ) (k : YConsts) (pr : ClsPar) (zs ps : ZsO (F3 P q) γ) :
    PivBoxW (F3 P q) γ cut k pr zs ps := by
  have h := QXFinal.legal_X P.densityBound hγ
  intro L ω j i t hf τ hτ _ x hx hn s b hbp
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn
  have hnr := (clsNW_none_iff.mp hn).1
  rcases tag_eq_root_or_windows_inside h hf.1 hτ hx with he | ⟨hlt, _⟩
  · exact (hnr ((rootInfo_ltYCx hτ).trans (congrArg some he.symm))).elim
  obtain ⟨_, ⟨hbk, y, hy, _, hyB⟩, _⟩ := pivIn_spec hbp
  have ht := (tagged_spec hx).1
  apply boxOK_of_earlier_meeting hγ hf.1 (by omega)
  obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx'
  have hrow := rowsAll_every_of_legal h (QUTreeF3.s_le_F3 P q γ)
    L ω j i t hf (cut L ω j i t) τ hτ p hp r hr
  have hyI := (Finset.mem_filter.mp hy).2
  exact ⟨hyB.1.trans (hyI.2.trans hrow.2.2), hrow.2.1.trans (hyI.1.trans hyB.2)⟩

end QPCodex

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPCodex
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem boxOK_of_earlier_meetingg {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L j : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω)
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {b : PX.FH.BirthRec} (hk : b.k + 2 ≤ j)
    (hm : b.B.Meets (ctxG ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).runAt γ ω L j).2
      (St (F3g Crec P q) γ ω L j) i)) :
    QUBxRowsRef.BoxOK (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) b := by
  let F := (F3g Crec) P q
  let J := ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i
  let R := reach F.bp (F.P γ) (j + 1) + 1
  let r := F.bp.Kcmp * (F.P γ).a (b.k + 1) +
    (reach F.bp (F.P γ) (b.k + 1) + F.bp.Cinv * (F.P γ).a (b.k + 1) + 3)
  intro v hv hB
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hv
  change β.B = b.B at hB
  obtain ⟨_, _, hBS, hmeet, hlen⟩ := QPBX.rec_facts (QXFinal.legal_X P.densityBound hγ)
    hω L j (key F γ ω L j i) β hβ
  have hg := QPBX.gG_le F.par β.k
  change (QPBX.gG F.par β.k : ℝ) ≤ 216 * (QPConstEx.aT (β.k + 1) : ℝ) at hg
  have hlen' : β.S.len ≤ 216 * QPConstEx.aT (b.k + 1) := by
    rw [← hβk]
    exact_mod_cast ((Nat.cast_le (α := ℝ)).mpr hlen).trans hg
  have hsum : β.S.len + r ≤ R := guard_add_pad (P := P) (q := q) (γ := γ) hk hlen'
  have hBm : β.B.Meets J := by rw [hB]; exact hm
  have htouch : β.S.Meets J := ⟨hBS.1.trans hBm.1, hBm.2.trans hBS.2⟩
  have hlength : β.S.hi - β.S.lo + 1 ≤ (β.S.len : ℤ) := by unfold PP.Iv.len; omega
  have hsize : (β.S.len : ℤ) + r ≤ (R : ℤ) := by exact_mod_cast hsum
  have hbox : boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i = boxOf 0 L J R := by
    unfold boxG
    rw [QUBxRowsSrc.St_clock]
    rfl
  rw [QUBxRowsSrc.Qu_key, hbox]
  change (boxOf 0 L β.S r).sites ⊆ _
  apply clipped_boxes_sub
  · have := htouch.2; omega
  · have := htouch.1; omega
  · have hm' := hmeet.1
    change β.S.lo ≤ max ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1)
      ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).hi) at hm'
    rw [hbox] at hm'
    have hle : (boxOf 0 L J R).lo ≤ (boxOf 0 L J R).hi := by
      unfold Birth.Geometry.Ival.hi; omega
    omega

end QPCodex
