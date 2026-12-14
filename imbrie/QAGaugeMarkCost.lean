import imbrie.QAGaugeMark
import imbrie.QAGaugeCover

/-! # The bare start costs at most two per lower column -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW
namespace QAGauge.Track

section Bare
variable {L : ℕ} {Z Z' : GState L} {G : Finset (Fin L)} {Q : Finset ℤ} {o : QPBXTCCertP.OwnW}
    {x y : QPT2Cat.crd Q → ℝ}

theorem charged (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
    (hx : I1RLRun.BareOK (QPT2Cat.ofSample Q x) 0 Z) (hy : I1RLRun.BareOK (QPT2Cat.ofSample Q y) 0 Z')
    {i : Z.st.aIdx} (hd : 2 * (atStart Z G o x y).debit E i ≠ 0) :
    ∃ src, (Z.st.atom i).kind = .bare src ∧ Disjoint (bareSites src) (ownCore L o) ∧
      ¬ quiet G o src ∧ ∃ k : QPT2Cat.crd Q, k.1 = QFEtStart.bareC src ∧ x k ≠ y k ∧
        (atStart Z G o x y).debit E i ≤ |x k - y k| := by
  have hn := (mul_ne_zero_iff.1 hd).2
  have hp : (atStart Z G o x y).pick i := by
    by_contra hh
    exact hn (ite_eq_right hh)
  obtain ⟨src,hs,hdis⟩ := hp
  have hq : ¬ quiet G o src := fun hq => hn (atStart_noCharge E hx hy hs hq)
  have hl : (atStart Z G o x y).debit E i ≤ |sampleVal Q x (QFEtStart.bareC src) - sampleVal Q y (QFEtStart.bareC src)| := by
    have hz : shiftOp (0 : Config L → ℝ) = 0 := by simp [shiftOp]
    unfold debit residual
    rw [ite_eq_left ((atStart_pick hs).2 hdis), atStart_mark hs, ite_eq_right hq,hz,sub_zero,
      hx i _ hs,hy _ _ (QFEgLd.kind_eaU_bare E hs)]
    exact bare_move_sample _
  have hh := lt_of_lt_of_le (lt_of_le_of_ne (debit_nonneg _ _ _) (Ne.symm hn)) hl
  have hm : QFEtStart.bareC src ∈ QPT2Cat.crd Q := by
    by_contra hm
    simp [sampleVal,hm] at hh
  simp only [sampleVal,hm,↓reduceDIte] at hh hl
  exact ⟨src,hs,hdis,hq,⟨_,hm⟩,rfl,sub_ne_zero.1 (abs_pos.1 hh),hl⟩

end Bare

section Rows
variable {L : ℕ} {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {G : QPBXTCCertP.DRGeoP}
    {C : I1BRun.Consts} {dstar : ℝ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class}
    {Pl : QPBXTCCert.Plan T F γ L e n c C dstar} {v : Fin c.rows.length} {o : QPBXTCCertP.OwnW}

def CoreOK (F : QPRun.RuleFam) (γ : ℝ) (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) : QPBXTCCertP.OwnW → Prop
  | .free _ => True
  | .core b => QPGeoFz.safeK F γ 2 c h b ∧ 0 ≤ b.S.hi

theorem off_column (ho : QPBXTCCertP.OwnAt G Pl v o) (hc : CoreOK F γ c (c.rows.get v) o)
    {src : Fin L ⊕ Fin (L+1)} (hd : Disjoint (bareSites src) (ownCore L o))
    (hq : ¬ quiet (insideS0 L c (c.rows.get v)) o src)
    {k : QPT2Cat.crd (QPT2Cat.QuC e)} (hk : k.1 = QFEtStart.bareC src) :
    QPGeoFz.distK c (c.rows.get v) k.1 = 0 ∧ Pl.d.pivot (Pl.d.group v) k ≠ some v := by
  obtain ⟨i,hi,hm⟩ := Finset.not_disjoint_iff.1 (fun h => hq (.inl h))
  have ha := (Finset.mem_filter.1 hm).2
  refine ⟨by rw [hk]; exact bare_dist_zero_S0 src i hi ha,?_⟩
  cases o with
  | core b => exact off_core_S0 ho hc.1 hc.2 hd i hi ha k hk
  | free s =>
    intro hp
    obtain ⟨-,-,-,-,hpiv,-⟩ := (show QPBXTCCertP.FreeOwnAt Pl v s from ho)
    exact hq (.inr ⟨s,rfl,hk.symm.trans ((hpiv k).1 hp)⟩)

end Rows
end QAGauge.Track
