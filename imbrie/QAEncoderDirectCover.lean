import imbrie.QAEncoderDirect
import imbrie.QAGaugeWindow
import imbrie.QFEgSep

/-! # The selected pivots cover every old gate on the interior -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP
namespace QAAligned

variable {L j k : ℕ} {e : CD.Key}

theorem post_sub (L : ℕ) (e : CD.Key) (k : ℕ) : QAGauge.postBox L e k ⊆ inner L e k :=
  QULd.inner_anti (Nat.le_add_right _ _)

theorem next_sub (L : ℕ) (e : CD.Key) (k : ℕ) : inner L e (k+1) ⊆ QAGauge.postBox L e k :=
  (QULd.inner_anti (QULk.dK_le_dKg _ _ _ _ _)).trans (QAGauge.next_post e k)

theorem inner_anti (L : ℕ) (e : CD.Key) : Antitone (inner L e) :=
  antitone_nat_of_succ_le fun i => (next_sub L e i).trans (post_sub L e i)

theorem guard_box {B G H : PP.Iv} {r d g : ℕ}
    (hB : B.Sub G) (hB' : B.Sub H) (hG : G.len ≤ g) (hH : H.len ≤ g)
    (hg : g ≤ r) (hd : r + 2*g ≤ d) {x : Fin L}
    (hx : x ∈ clip L G) (hx' : x ∈ QULd.inner L (QPT2Cat.Qu e) d) :
    (boxOf 0 L H r).sites ⊆ QPT2Cat.Qu e := by
  rw [mem_clip] at hx
  have h1 := hB.1
  have h2 := hB.2
  have h3 := hB'.1
  have h4 := hB'.2
  have h5 := B.le
  unfold PP.Iv.len at hG hH
  intro y hy
  have hy' : (boxOf 0 L H r).lo ≤ y ∧ y ≤ (boxOf 0 L H r).hi := Finset.mem_Icc.1 hy
  rw [QPKeys.boxOf_lo, QPKeys.boxOf_hi] at hy'
  have h0 : 0 ≤ y := by omega
  have hl : y < L := by omega
  let s : Fin L := ⟨y.toNat,by omega⟩
  have he : (s.val : ℤ) = y := Int.toNat_of_nonneg h0
  rw [← he]
  exact QULd.mem_inner.1 hx' s (by omega) (by omega)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

omit [QRPC.Adm Crec] in
theorem birth_bound (hγ : (F₀).InRange γ) (hω : AJGood.UnitBox ω)
    {b : FH.BirthRec} (hb : b ∈ QPT2Code.locHist F₀ γ L ω j e) :
    b.B.Sub b.S ∧ b.S.len ≤ 216 * QPConstEx.aT (b.k+1) := by
  obtain ⟨_,_,hBS,_,hlen⟩ := QPBX.rec_facts (QXFinal.legal_X P.densityBound hγ) hω L j e b hb
  have hg := QPBX.gG_le (F₀).par b.k
  change (QPBX.gG (F₀).par b.k : ℝ) ≤ 216 * (QPConstEx.aT (b.k + 1) : ℝ) at hg
  exact ⟨hBS,by exact_mod_cast ((Nat.cast_le (α := ℝ)).mpr hlen).trans hg⟩

theorem birth_box (hγ : (F₀).InRange γ) (hω : AJGood.UnitBox ω)
    {b : FH.BirthRec} (hb : b ∈ QPT2Code.locHist F₀ γ L ω j e)
    {x : Fin L} (hx : x ∈ clip L b.S) (hx' : x ∈ inner L e (b.k+1)) :
    QUBxRowsRef.BoxOK F₀ γ L ω j e b := by
  intro q hq hB
  obtain ⟨a,ha,hak,rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  change a.B = b.B at hB
  obtain ⟨hBS,hG⟩ := birth_bound hγ hω hb
  obtain ⟨hAS,hH⟩ := birth_bound hγ hω ha
  rw [hB] at hAS
  rw [hak] at hH
  change (boxOf 0 L a.S (QULfGate.boxRad F₀ γ b.k)).sites ⊆ _
  refine guard_box hBS hAS hG hH ?_ ?_ hx hx'
  · rw [QULk.boxRad_F3g]
    omega
  rw [QULk.boxRad_F3g,QULq.dKg_succ_B (by decide) (by decide)]
  have hr := (QPConstEx.aT_ratio_nat (b.k+1)).1
  rw [Nat.add_assoc, show 1+1 = (2:ℕ) by decide] at hr
  omega

theorem covered (hγ : (F₀).InRange γ) (hω : AJGood.UnitBox ω)
    (i : (QPT2Cover.St F₀ γ ω L j).ord.idx) (keep : QPBXT.SInfo L → Bool)
    (u : QPBXTC.CLEx L) (h : QPT2Cat.KRow) :
    Covered (QPFRow.rowII T₀ F₀ γ L (QPT2Cover.key F₀ γ ω L j i)
      (QPBXTCCert.recC F₀ γ L ω j i (fun _ => true) keep u) h) (QPT2Cover.key F₀ γ ω L j i) := by
  intro m _ q hq hh
  change q ∈ I1OpRun.birthsAt (QPBXTCCert.recC F₀ γ L ω j i (fun _ => true) keep u).hist m at hq
  rw [QFEgSep.recC_hist] at hq
  obtain ⟨b,hb,hk,rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  subst m
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hh
  have hB := birth_box hγ hω hb hx hx'
  change b ∈ (QPBXTCCert.recC F₀ γ L ω j i (fun _ => true) keep u).piv
  rw [QFEgSep.recC_piv,List.mem_filter]
  exact ⟨hb, by simp only [QPBXY.pivOf, Bool.true_and, decide_eq_true_eq]; exact hB⟩

end QAAligned
