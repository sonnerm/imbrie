import imbrie.QAGaugeMarkCost

/-! # Initial terms at the reduced distance
An off-pivot movement at zero distance still has low kind. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW QAGauge.Track
namespace QAWide

section Rows
variable {L : ℕ} {Z Z' : GState L} {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ}
    {G : QPBXTCCertP.DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {e : CD.Key} {n : ℕ}
    {c : QPT2Cat.T2Class} {Pl : QPBXTCCert.Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} {o : QPBXTCCertP.OwnW} {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}

theorem low_of_move (hP : QPBXTCCertP.AdmP G Pl)
    (hD : G.dist = fun c h k => QPGeoFz.distK c h k / 512)
    (hxy : QPFRowRad.JointP (QPGateL.domRGap T F γ L e c) (Pl.d.pivot (Pl.d.group v)) x y)
    {k : QPT2Cat.crd (QPT2Cat.QuC e)} (hk : x k ≠ y k)
    (hd : QPGeoFz.distK c (c.rows.get v) k.1 = 0)
    (hoff : Pl.d.pivot (Pl.d.group v) k ≠ some v) :
    k ∈ QPDR.piv (Pl.d.pivot (Pl.d.group v)) ∧ Pl.kind v k = .low := by
  cases hp : Pl.d.pivot (Pl.d.group v) k with
  | none =>
    obtain ⟨-,-,u,-,hy⟩ := hxy
    exact absurd (by rw [hy]; simp [SLRows.dilB,hp]) hk
  | some w =>
    have hw : w ≠ v := by intro h; subst w; exact hoff hp
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,by simp [hp]⟩,?_⟩
    rw [(hP.1 v).2 k w hp hw,hD]
    simp only [hd,zero_div,ite_eq_right (lt_irrefl _)]

theorem start_cost (hP : QPBXTCCertP.AdmP G Pl)
    (hD : G.dist = fun c h k => QPGeoFz.distK c h k / 512)
    (ho : QPBXTCCertP.OwnAt G Pl v o) (hc : CoreOK F γ c (c.rows.get v) o)
    (hxy : QPFRowRad.JointP (QPGateL.domRGap T F γ L e c) (Pl.d.pivot (Pl.d.group v)) x y)
    (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (hu : QFEgLd.BareUniq Z)
    (hx : I1RLRun.BareOK (QPT2Cat.ofSample (QPT2Cat.QuC e) x) 0 Z)
    (hy : I1RLRun.BareOK (QPT2Cat.ofSample (QPT2Cat.QuC e) y) 0 Z') :
    2 * (atStart Z (QAGauge.insideS0 L c (c.rows.get v)) o x y).total E ≤
      QPDRA2.rho (QPDR.piv (Pl.d.pivot (Pl.d.group v))) (fun k => QAGauge.lowCost (Pl.kind v k)) x y := by
  unfold total QPDRA2.rho
  rw [Finset.mul_sum]
  refine (le_abs_self _).trans (QAGauge.sum_unique _ _ (fun k => mul_nonneg (QAGauge.lowCost_nn _) (abs_nonneg _))
    (fun j k => ∃ src, (Z.st.atom j).kind = .bare src ∧ k.1 = QFEtStart.bareC src) ?_ ?_)
  · rintro j _ j' _ k ⟨src,hsrc,hk⟩ ⟨src',hsrc',hk'⟩
    obtain rfl := QFEtStart.bareC_injective (hk.symm.trans hk')
    exact hu j j' src hsrc hsrc'
  · intro j _ hn
    obtain ⟨src,hs,hd,hq,k,hk,hne,hl⟩ := charged E hx hy hn
    obtain ⟨hz,hp⟩ := off_column ho hc hd hq hk
    obtain ⟨hm,hkind⟩ := low_of_move hP hD hxy hne hz hp
    refine ⟨k,hm,⟨src,hs,hk⟩,?_⟩
    change |_| ≤ QAGauge.lowCost (Pl.kind v k) * |x k - y k|
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (debit_nonneg _ _ _)),hkind,QAGauge.lowCost]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)

end Rows

end QAWide
