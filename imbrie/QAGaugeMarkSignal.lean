import imbrie.QAGaugeMark
import imbrie.QAGaugeCover
import imbrie.QAGaugeTrackRow
import imbrie.QAGaugeLost

/-! # The initial diagonal shift reads exactly the free lead -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {G : Finset (Fin L)} {Q : Finset ℤ} {o : QPBXTCCertP.OwnW}
    {x y : QPT2Cat.crd Q → ℝ} {u v : Config L} {s : ℤ} {b : FH.BirthRec}

theorem only_field (huv : ∀ i ∉ G, u i = v i) {i : Z.st.aIdx}
    (h : (atStart Z G o x y).piece i u ≠ (atStart Z G o x y).piece i v) :
    ∃ src, (Z.st.atom i).kind = .bare src ∧ fieldAt o src := by
  unfold piece at h
  split at h
  next hp =>
    obtain ⟨src,hs,_⟩ := hp
    rw [atStart_mark hs] at h
    split at h
    next hq =>
      refine ⟨src,hs,?_⟩
      rcases hq with hd | hf
      · have he := spinFactor_congr u v src (fun i hi => huv i (Finset.disjoint_left.1 hd hi))
        exact False.elim (h (by unfold movement; rw [he]))
      · exact hf
    · exact False.elim (h rfl)
  · exact False.elim (h rfl)

theorem signal_core (huv : ∀ i ∉ G, u i = v i) :
    (atStart Z G (.core b) x y).signal u v = 0 := by
  refine Finset.sum_eq_zero fun i _ => sub_eq_zero.2 (Classical.byContradiction fun h => ?_)
  obtain ⟨_,_,_,h',_⟩ := only_field huv h
  cases h'

theorem signal_free (huv : ∀ i ∉ G, u i = v i) (hu : QFEgLd.BareUniq Z)
    {t : Fin L} (ht : (t.val : ℤ) = s) {i : Z.st.aIdx} (hi : (Z.st.atom i).kind = .bare (.inl t)) :
    (atStart Z G (.free s) x y).signal u v = movement x y (.inl t) u - movement x y (.inl t) v := by
  subst s
  unfold signal
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have hq : quiet G (.free t.val) (.inl t) := .inr ⟨_,rfl,rfl⟩
    have hp : Disjoint (bareSites (.inl t)) (ownCore L (.free t.val)) := disjoint_bot_right
    unfold piece
    rw [ite_eq_left ((atStart_pick hi).2 hp),atStart_mark hi,ite_eq_left hq]
  · intro j _ hne
    refine sub_eq_zero.2 (Classical.byContradiction fun h => ?_)
    obtain ⟨src,hj,r,hr,hsrc⟩ := only_field huv h
    cases hr
    have he : src = .inl t := QFEtStart.bareC_injective hsrc
    subst src
    exact hne (hu _ _ _ hj hi)

section Rows
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {c : QPT2Cat.T2Class}

theorem same_outside (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (L : ℕ)
    (e : CD.Key) (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) (pl : Config L) :
    let ρ := QRM12N.rowC T F γ sp L e c h
    ∀ i ∉ insideS0 L c h, ρ.u pl i = ρ.u' pl i := by
  intro ρ i hi
  by_contra hn
  exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _,QPGeoFz.act_sub_S0 c h (affected (pl := pl) hn)⟩)

theorem row_signal_free (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (sp : ℕ → ℝ)
    (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) (x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) (h0 : 0 ≤ s) (hlt : s.toNat < L) :
    let ρ := QRM12N.rowC T F γ sp L e c h
    let t := pair ρ x y
    let pl := (t.rA ρ.clock).Y.st.plus
    let a := atStart (t.rA 0).Y (insideS0 L c h) (.free s) x y
    let lead := QPBXTCCertP.OwnW.lead (QRM11.prov T F γ) L e c h (.free s)
    a.signal (ρ.u pl) (ρ.u' pl) = lead y - lead x := by
  intro ρ t pl a lead
  let R := QUO2aRun.frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x)
  let cn := QUO2aRun.modeOf ρ.tst
  let i : Fin L := ⟨s.toNat,hlt⟩
  have hp : pl = F.plus L := QPFRowGen.runG_plus ρ R cn x ρ.clock
  have hs : (i.val : ℤ) = s := Int.toNat_of_nonneg h0
  have hi : ((t.rA 0).Y.st.atom (.inl (.inl i))).kind = .bare (.inl i) := rfl
  unfold a lead
  refine (signal_free (Z := (t.rA 0).Y) (x := x) (y := y) (same_outside T F γ sp L e c h pl)
    (QFEgLd.bareUniq_runG ρ R cn x 0) hs hi).trans ?_
  rw [← bare_eq_lead T F γ sp h c y h0 hlt,← bare_eq_lead T F γ sp h c x h0 hlt,hp,bare_read,bare_read]
  unfold movement i ρ
  ring

end Rows
end QAGauge.Track
