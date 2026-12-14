import imbrie.QAEncoderAnchorTop
import imbrie.QAEncoderFlatLedger
import imbrie.QAEncoderLeaderTop
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCLinkF3

/-! # Aggregate displacement allowance at the cap -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX QPT2Cover QPBXT QPBXTC QPBXTCLink

namespace QAEncoder.Flat.Meter
variable {L : ℕ} {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => QXFinal3.F3g Crec P QUConst.qStar

theorem budget (hγ : (F).InRange γ) {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {a : CLEx L}
    (ha : a ∈ labelingsC (stdPlanC (cutYO F γ (2/3) L ω j i t)) (texShellAtC F γ ω L j i t))
    (sd : List ℕ → Bool) :
    let f : Frame L := ⟨a,QPCodex.CellRule.physicalClock F γ L ω j i t (cutYO F γ (2/3) L ω j i t),
      sd,cutYO F γ (2/3) L ω j i t,QPBXEncF.newCells F γ ω L⟩
    f.fee (slim a) [] (CD.lo (key F γ ω L j i)+1) ≤ 2048 * grade F γ ω L j i := by
  intro f
  let c := CD.lo (key F γ ω L j i)+1
  let H := insert c f.U
  let σ := sinfo ((F).Pr γ ω) j ((F).runAt γ ω L j).1 i t
  have hl := QXFinal.legal_X P.densityBound hγ
  have hgr : Anchors.unit j ≤ grade F γ ω L j i := scale_le_grade hl hf.1 hf.2.2.1
  have host := Anchors.root_host hγ hf ha
  rw [← tracked a] at host
  have hr := Anchors.root_rate j (H := H) host hgr
  have hb := budget_root (f := f) hγ hf rfl
  have hp : Live f a [] := ⟨Thread.physical_slots ha, Launch.atC_nil _⟩
  have hsub : f.reach (slim a) [] ⊆ H := (QREBAnc.reachC_sub_reachF f.cells f.U _ _).trans
    ((Leaders.reach_subset (slim a).toL (Subset.refl _)).trans (subset_insert _ _))
  obtain ⟨site,_⟩ := (St F γ ω L j).part.phys_nonempty
    ((QPBXTCRows.book_of_wf (QUWt.wf_runAt hl hf.1 L j)).ord i).1
  have hn : (img σ.S).Nonempty := QPBXBitsGeo.img_nonempty (QPBXW3.winS_nonempty _ _ _ _ site)
  have hk (u : Fin t.conns.length) : Bound f (7*j) (.tex ((texAt F γ ω L j).atom (t.conns.get u))) 0 :=
    Bound.hidden le_rfl rfl
  have hc := shell_cost (σ := σ) (cc := 1) (κ := kz ((F).Pr γ ω) (St F γ ω L j) i t)
    (nums := numD (St F γ ω L j) i t) (bs := fun _ => 0) hb hk hn
    (ShellIx.conns_length t) ha hp hsub (mem_insert_self c f.U)
  simp only [sum_const_zero,add_zero,rate] at hc
  push_cast at hc
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hc,hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) (Digits.size H))]

end QAEncoder.Flat.Meter
