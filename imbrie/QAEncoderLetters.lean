import imbrie.QAShellEffect
import imbrie.QAShellSize
import imbrie.QAShellReset

/-! # Pointwise motion of the seed and connector letters at the reset grade -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAShell
variable {L j : ℕ} {κ : Type} {W ε : ℝ}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {K V : Finset (Fin L)} {p : Params} {Y : GState L}
variable {Z : GState L} {tb : κ → Y.st.aIdx → ℝ} {e : I1RLDefs.LocIso (QUNear.UL L) Y Z}
  {i₀ : Y.st.ord.idx} {t : ShellIx Y.st.aIdx} {k : Y.st.aIdx}

theorem reset_fraction (hp : p.Valid) (hf : p = {QPConstEx.PT p.ε with rq := p.rq})
    (a : QULocNF.AccN p Y.st (QUNv.lF p Y)) :
    23/50 * ((Y.st.ord.entry a.1.1).grade : ℝ) ≤ Weak.reset p Y.st a.1.1 := by
  have hs := WeakA.mem_selSet_of_mem_sel p
    (I1JNat.mem_short_sel p Y.st (QUNv.lF p Y) (I1JNat.acc_short p Y.st (QUNv.lF p Y) a))
  have ht := Weak.ashell_le_reset' p Y.st hp hs.1
  have hh : p.ashell Y.st.k = QPConstEx.ashT Y.st.k :=
    (congrArg (fun q => Params.ashell q Y.st.k) hf).trans (QPConstEx.PT_ashell p.ε _)
  rw [hh] at ht
  have hn : (Y.st.ord.entry a.1.1).grade < p.a (Y.st.k + 1) := hs.2
  have h := hn.le.trans (hp.a_double _)
  have ha : p.a = QPConstEx.aT := congrArg Params.a hf
  rw [ha] at h
  have h' : ((Y.st.ord.entry a.1.1).grade : ℝ) ≤ 2 * (QPConstEx.aT Y.st.k : ℝ) := by exact_mod_cast h
  linarith only [h',QPConstEx.ashT_ge Y.st.k,Nat.cast_le (α := ℝ) |>.mpr ht,Nat.cast_nonneg (α := ℝ) (QPConstEx.aT Y.st.k)]

theorem seed_letter (hw : 0 ≤ W) (he : 0 < ε) (hu : ε ≤ 1)
    (hd : ∀ c, 0 ≤ dv c)
    (hm : QAGauge.Monitor K W ε 157 S φ dv tb e)
    (ho : I1RLDefs.oSupp Y i₀ ⊆ K) (hr : Weak.reset p Y.st i₀ ≤ (Y.st.ord.entry i₀).grade) (t : ShellIx Y.st.aIdx) :
    ‖(Z.st.ord.entry (QUNear.eoU e i₀)).op - (Y.st.ord.entry i₀).op‖ ≤
      rate ε (Y.st.ord.entry i₀).weight (Weak.reset p Y.st i₀) * effect W ε S φ dv (Weak.tGrade p Y.st i₀ t) (Y.st.ord.entry i₀).anchor := by
  refine (hm.ord i₀ ho).trans (le_trans ?_ (move_le (ψ := fun c => φ c (Y.st.ord.entry i₀).anchor) hw he hu hd _ ?_))
  · refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (hd c)
    unfold QPS2.env
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he hu ?_) (by positivity)
    gcongr
  · intro c _
    exact sub_le_sub_left (Nat.cast_le.mpr (Weak.reset_le_tGrade p Y.st i₀ t)) _

theorem conn_region (hb : I1RPShell.Book Y) (ht : t ∈ Weak.shells Y.st i₀) (hk : k ∈ t.conns) :
    (Y.st.atom k).IsPos ∧ (I1RLDefs.aSupp Y k).Nonempty ∧ I1RLDefs.aSupp Y k ⊆ QULocShell.recClos Y i₀ := by
  obtain ⟨h1,h2⟩ := I1RPShell.conn_meets (hb.ord i₀)
    (PZ.mem_conn_of_mem_shells Y.st i₀ ht hk)
  refine ⟨h1,?_,QULocShell.allClos_recClos Y i₀ k h2⟩
  obtain ⟨z,hz⟩ := h2
  exact ⟨z,Finset.mem_union_left _ (Finset.mem_inter.1 hz).1⟩

theorem connector_letter (hw : 0 ≤ W) (he : 0 < p.ε) (hu : p.ε ≤ 1)
    (hd : ∀ c, 0 ≤ dv c) (hs : QAGauge.Triangle.Slow φ)
    (hm : QAGauge.Monitor K W p.ε 157 S φ dv tb e)
    (hr : 23/50 * ((Y.st.ord.entry i₀).grade:ℝ) ≤ Weak.reset p Y.st i₀)
    (hg : QAGauge.Triangle.Region K V (QULocShell.recClos Y i₀) (Y.st.ord.entry i₀).anchor j (Y.st.ord.entry i₀).grade) (hb : I1RPShell.Book Y)
    (ht : t ∈ Weak.shells Y.st i₀) (hk : k ∈ t.conns) :
    (atom e k).move ≤ QAGauge.bracket Y.st (p.ε ^ (157:ℝ)) k * effect W p.ε S φ dv (Weak.tGrade p Y.st i₀ t) (Y.st.ord.entry i₀).anchor := by
  obtain ⟨hp,hne,hh⟩ := conn_region hb ht hk
  have hn : ¬ (Y.st.atom k).IsTable := by
    obtain ⟨_,_,_,_,h⟩ := hp
    rintro ⟨_,_,h'⟩
    rw [h] at h'
    cases h'
  rw [bracket_rate he]
  refine (hm.atom k (hh.trans hg.inside)).trans ?_
  simp only [QFEcFrz.aBd_ntab hn]
  refine move_le hw he hu hd _ ?_
  intro c _
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_eq_inf' hne (φ c)
  rw [QRS4C.sFloor,dite_eq_left hne,hz']
  have hv := hs c (Y.st.ord.entry i₀).anchor z (Y.st.ord.entry i₀).grade (by
    obtain ⟨h1,h2⟩ := hg.close z (hh hz)
    unfold QAGauge.Triangle.within
    omega)
  have hl : (Y.st.atom k).grade ≤ (t.conns.map fun a => (Y.st.atom a).grade).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hk)
  have hm' : (Weak.reset p Y.st i₀ : ℝ) + (Y.st.atom k).grade ≤ (Weak.tGrade p Y.st i₀ t) := by
    exact_mod_cast Nat.add_le_add_left hl (Weak.reset p Y.st i₀)
  linarith only [hv,hm',hr,Nat.cast_nonneg (α := ℝ) (Y.st.ord.entry i₀).grade]

end QAShell
