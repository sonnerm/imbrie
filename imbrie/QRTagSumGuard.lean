import imbrie.QRTagSumClock
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QXFinal3
import imbrie.QPBXTCStopRule
import imbrie.QUY2Erase

/-! # QRTagSumGuard · a core owner supplies a full guard centred inside the key (PDF Lemma 2.4)

Log: `QR_TAGSUM_log.md`. New file; nothing existing edited.

At `F3g Crec P q`, for a retained row `x` (`clsW … x.1 = none`) and a birth `b` of the local history with `BoxOK`,
an active site `y` of the row in the quantum interval of `b`: `y ∈ Qu e` and, if `y` lies in the component
`Reg (csW …) K_A tg w`, the whole integer interval `[y − K a, y + K a]` (any integer `K ≤ K_A`, `a = a_{b.k+1}`)
lies in that component. The interval is not clipped.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRTagSum

open ImbrieModel PX QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXTCCert QPBXTCCertYC QPBXTCCls QPClsWin QXFinal3 QPBXTCStop QUY2Erase

section Guard
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- A retained row of the record of `selY` is a tagged row of an unclassified node (not the outer tag, not
`P_*`), under the six class budgets. -/
theorem retained_row (hγ : (F3g Crec P q).InRange γ) {cut : CutFam (F3g Crec P q) γ} {k : YConsts}
    {pr : ClsPar} {zs ps : ZsO (F3g Crec P q) γ} (hBud : ClsBudgetsW (F3g Crec P q) γ cut k pr zs ps)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P q) γ cut L ω j i t) (hne : lEvalC τ ≠ 0) {r : KRow}
    (hr : r ∈ (recY (F3g Crec P q) γ k (clsW (F3g Crec P q) γ pr zs ps) L ω j i t τ).rows) :
    ∃ x ∈ tagF (F := F3g Crec P q) (γ := γ) ω τ, x.2 = r ∧ rootInfo τ ≠ some x.1 ∧
      ¬ PstarW (histF (F3g Crec P q) γ L ω j i) (rootInfo τ) (tagF (F := F3g Crec P q) (γ := γ) ω τ) x.1 := by
  obtain ⟨x, hx, hxr, hsel⟩ := rec_row_tagged hτ hr
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := clsBudgets_of_W hBud
  have hnone := (selY_keep_iff _ γ cut k _ hO hZ hP hT hS hSh hf hτ hne x.1).mp hsel
  have hg := gradePosR_F3g (Crec := Crec) P q hγ cut L ω j i t hf τ hτ hne x hx
  obtain ⟨-, hn⟩ := effF_clsW_none hg hnone
  have hn' : clsNW _ _ _ _ _ _ _ _ _ = none := hn
  obtain ⟨h1, -, -, -, h5, -⟩ := clsNW_none_iff.mp hn'
  exact ⟨x, hx, hxr, h1, h5⟩

/-- **PDF Lemma 2.4**: the guard interval of a core owner. -/
theorem core_interval (hγ : (F3g Crec P q).InRange γ)
    {pr : ClsPar} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L}
    {x : SInfo L × KRow}
    (hx : x ∈ tagF (F := F3g Crec P q) (γ := γ) ω τ)
    (hp : ¬ PstarW (histF (F3g Crec P q) γ L ω j i) (rootInfo τ) (tagF (F := F3g Crec P q) (γ := γ) ω τ) x.1)
    {K : ℕ} (hK : (K : ℝ) ≤ pr.KA) {b : PX.FH.BirthRec} (hbH : b ∈ histF (F3g Crec P q) γ L ω j i)
    (hbox : QUBxRowsRef.BoxOK (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) b)
    {y : ℤ} (hy : y ∈ act x.2) (hq : InQ b y) {w : ℤ}
    (hbxR : ∀ z ∈ QUBxRowsRef.bbox (F3g Crec P q) γ L b.k b.S,
      z ∈ Reg (csW (F3g Crec P q) γ ω j i τ) pr.KA (tgF (F3g Crec P q) γ) w) :
    y ∈ Qu (key (F3g Crec P q) γ ω L j i) ∧
      ↑(Finset.Icc (y - K * (tgF (F3g Crec P q) γ b : ℕ)) (y + K * (tgF (F3g Crec P q) γ b : ℕ))) ⊆
        Reg (csW (F3g Crec P q) γ ω j i τ) pr.KA (tgF (F3g Crec P q) γ) w := by
  have h := QXFinal.legal_X P.densityBound hγ
  -- the row is a row of a shell: `0 ≤ y ≤ L - 1`
  obtain ⟨p, hp', hx'⟩ := List.mem_flatMap.mp hx
  obtain ⟨r, hr, hrx⟩ := List.mem_map.mp hx'
  obtain ⟨-, hkr⟩ := QPBXTCRows.shellRows_toL (plusRun (F3g Crec P q) γ ω L)
    (QPT2RL.actRow (F3g Crec P q) γ L ω) (fun _ => True) τ (QRYCBlk.cAll_true τ) p hp'
  obtain ⟨z, z', hkr⟩ := hkr r hr
  have hrx' : r = x.2 := congrArg Prod.snd hrx
  subst hrx'
  have hsr := QRYCBlk.act_mem_range hkr hy
  -- `y ∈ b.S`, `y ∈ bbox b.k b.S ⊆ Qu e`
  obtain ⟨-, -, hBS, -, -⟩ := QPBX.rec_facts h hf.1 L j (key (F3g Crec P q) γ ω L j i) b hbH
  have hyS : b.S.lo ≤ y ∧ y ≤ b.S.hi := ⟨hBS.1.trans hq.1, hq.2.trans hBS.2⟩
  have hyb : y ∈ QUBxRowsRef.bbox (F3g Crec P q) γ L b.k b.S := by
    unfold QUBxRowsRef.bbox I1WRun.boxS
    simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc]
    exact QPKeys.mem_boxOf (L := L) (J := b.S) hyS.1 hyS.2 hsr.1 hsr.2
  have hqm : (b.C, b.B, b.S) ∈ I1OpRun.birthsAt (locHist (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i)) b.k :=
    List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hbH, by simp⟩, rfl⟩
  have hyQ : y ∈ Qu (key (F3g Crec P q) γ ω L j i) := hbox _ hqm rfl hyb
  have hyR := hbxR y hyb
  refine ⟨hyQ, fun z hz => ?_⟩
  have hcs : b ∈ csW (F3g Crec P q) γ ω j i τ :=
    cand_mem_coresW hx (tagged_spec hx).2 hp hbH hy hq
  have hKA0 : 0 ≤ pr.KA := le_trans (Nat.cast_nonneg _) hK
  refine gd_sub_reg hcs hyR (gd_of_inQ hKA0 hq) ?_
  have hz' := Finset.mem_Icc.mp (Finset.mem_coe.mp hz)
  have ha0 : (0 : ℝ) ≤ ((tgF (F3g Crec P q) γ b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : (K : ℝ) * (tgF (F3g Crec P q) γ b : ℕ) ≤ pr.KA * (tgF (F3g Crec P q) γ b : ℕ) :=
    mul_le_mul_of_nonneg_right hK ha0
  have hy1 : (b.B.lo : ℝ) ≤ y := by exact_mod_cast hq.1
  have hy2 : (y : ℝ) ≤ b.B.hi := by exact_mod_cast hq.2
  have h1 : ((y - K * (tgF (F3g Crec P q) γ b : ℕ) : ℤ) : ℝ) ≤ z := by exact_mod_cast hz'.1
  have h2 : (z : ℝ) ≤ ((y + K * (tgF (F3g Crec P q) γ b : ℕ) : ℤ) : ℝ) := by exact_mod_cast hz'.2
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

end Guard

end QRTagSum
