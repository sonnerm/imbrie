import imbrie.QACoreM4
import imbrie.QABalance

/-!
# A core born immediately before the row clock

The absorption rule removes every older table whose guard intersects the
new block. Other new tables are supported on disjoint cells. All retained
non-table atoms give equal diagonal entries at the two labels. Hence the
whole energy difference is the single signed birth gap.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS

namespace QALastBirth

variable {L : ℕ}

/-- An old table whose guard intersects the new block must be assigned. -/
theorem old_blind {Z : GState L} {R : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (hc : I1TStep.ClockH R bs) (ht : I1TCover.TabCoh Z.st R) (hx : I1MStep.X2 Z.st R)
    (τ : I1OpStep.TIx L bs) {u v : Config L} (huv : ∀ i, i ∉ clip L (I1OpStep.tB τ) → u i = v i)
    (j : Z.st.aIdx) (hj : (Z.st.atom j).IsTable) (hna : ¬ AsgAtom Z (I1OpStep.tB τ) j) :
    QUCore.dd (Z.st.atom j).op u v = 0 := by
  obtain ⟨K, ρ, hk⟩ := hj
  obtain ⟨hne, Pc, hPc, he⟩ := ht.reg j K ρ hk
  apply QUCore.dd_eq_zero_of_supp (hx j K ρ hk Pc hPc he)
  intro y hy
  apply huv y
  intro hyB
  have hm : Pc.guard.Meets (I1OpStep.tB τ) :=
    I1UBirth.meets_of_clip (Finset.not_disjoint_iff.mpr ⟨y, hy, hyB⟩)
  have hsub : clip L Pc.iv ⊆ clip L (I1OpStep.tB τ) :=
    clip_mono (hc.absorb _ (List.get_mem _ τ.1) Pc hPc hm)
  rw [he] at hsub
  obtain ⟨z, hz⟩ := hne
  exact hna ((QCPers.asgAtom_table hk).mpr ⟨z, Finset.mem_inter.mpr ⟨hz, hsub hz⟩⟩)

/-- Distinct same-clock tables read disjoint cells. -/
theorem new_blind {P : PX.Params} {Z : GState L} {R : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (D : Diag L) (hl : I1VFrame.BirthLoc P Z R bs) (hs : I1VFrame.BirthSep P Z R bs)
    (τ : I1OpStep.TIx L bs) {u v : Config L} (huv : ∀ i, i ∉ clip L (I1OpStep.tB τ) → u i = v i)
    (τ' : I1OpStep.TIx L bs) (hne : τ' ≠ τ) :
    QUCore.dd ((I1OpStep.stepData P D Z R bs).Ftab τ') u v = 0 := by
  apply QUCore.dd_eq_zero_of_supp (QUGCbBase.ftab_supp P D Z R bs hl hs τ')
  have hd := (I1OpStep.sPart L R).cell_disjoint
    (show I1OpStep.sCell R bs τ' ≠ I1OpStep.sCell R bs τ from fun h => hne (hs.cell_inj _ _ h))
  exact fun i hi => huv i fun h => Finset.disjoint_left.mp hd hi ((hl τ).1 h)

section Local
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : QPRLK.RowKey'')
  (x : QPT1Price.coords e → ℝ) {k : ℕ}

/-- Transfer the pre-step register facts to the actual post-pass state. -/
theorem old_at (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x) (hk : k < QPT1Price.jOf F.par e)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    {u v : Config L} (hoff : ∀ i, i ∉ clip L (I1OpStep.tB τ) → u i = v i) :
    let Z := QUP3.ZAy F par' γ L e r x k
    ∀ j, (Z.st.atom j).IsTable → ¬ AsgAtom Z (I1OpStep.tB τ) j →
      QUCore.dd (Z.st.atom j).op u v = 0 := by
  have hrun := QUGCdRun.h1_wRunC (par := par') (W := QPT1Def.WT F par' γ (QPRLT1.ofBox e x))
    (D := F.D L) (ω := QPRLT1.ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1.1)
    h.start rfl (QPT1Price.jOf F.par e) h.clock
  have hR := (hrun k hk.le).1.1
  have hc := h.clock k hk
  have hrunEq : QUP3.runAy F par' γ L e r x k =
      FC.wRunC par' (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (F.D L) (QPRLT1.ofBox e x) 0
        (FC.fstartY (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x)
          0 L (F.plus L))
        I1Geom.reg0 (QPRLT1.decH r.1.1) k := by
    rw [QPD7.runAy_eq]
    rfl
  dsimp only [QUP3.ZAy]
  rw [hrunEq]
  intro j hj hn
  apply old_blind hc.reg _ _ τ hoff j hj hn
  · exact FC.tabCoh_cpassC _ _ _ hR.tab
  · exact GF.SP2.x2_cpassC _ _ _ _ _ hR.x2

/-- Change only the interior label, in the exterior context of the first label. -/
theorem atInside (hD : F.D L = QPDFull.Dfull L)
    (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x)
    (hk : k < QPT1Price.jOf F.par e)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    (v : Config L) (hin : ∀ i ∈ clip L (I1OpStep.tB τ), v i = QPRLT1.labL r.1.2.2.2 i)
    (hoff : ∀ i, i ∉ clip L (I1OpStep.tB τ) → (QPRLT1.labL r.1.2.2.1 : Config L) i = v i) :
    QABalance.energy
        (QUO2aRun.runR F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x (k+1)).Y.st
        (QPRLT1.labL r.1.2.2.1) v =
      QACoreM4.lead F par' γ e r τ x := by
  have hBL := (QPD7.own_supp_loc F par' γ L e r x h hk).2.2.1
  have hBS := QRRA.own_sep_loc F par' γ L e r x h hk
  have hcell : (I1OpStep.sPart L (QPD7.Rj F par' γ L e r x k)).cell
      (I1OpStep.sCell (QPD7.Rj F par' γ L e r x k) (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k) τ) =
      clip L (QFEtM4.qOf r τ).2.2 := by
    have hrunEq : QUP3.runAy F par' γ L e r x k =
        FC.wRunC par' (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (F.D L) (QPRLT1.ofBox e x) 0
          (FC.fstartY (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x)
            0 L (F.plus L))
          I1Geom.reg0 (QPRLT1.decH r.1.1) k := by
      rw [QPD7.runAy_eq]
      rfl
    unfold QPD7.Rj
    rw [hrunEq]
    exact I1TAdm.cellS_of (h.clock k hk).reg (h.clock k hk).cells τ
  have hH := QFEtOff.hermZ F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k
  have ht := QRRA.ftab_canon (F.Pr γ (QPRLT1.ofBox e x)) (QUP3.ZAy F par' γ L e r x k)
    (QPD7.Rj F par' γ L e r x k) (QUP3.bsj r k) (F.D L) hD hH hBL hBS τ
  let g := QUCore.gC F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k
  have hat : ∀ j, g.asgA j = none →
      QUCore.dd ((QUP3.ZAy F par' γ L e r x k).inter.st.atom j).op
        (QPRLT1.labL r.1.2.2.1) v = 0 := by
    intro j ha
    have hn := (QUCore.asgA_none_iff _ _ _ _ _ j).mp ha τ
    by_cases hj : ((QUP3.ZAy F par' γ L e r x k).st.atom j).IsTable
    · exact old_at F par' γ e r x h hk τ hoff j hj hn
    · exact QUCore.unassigned_blind _ (QFEtBase.atomSupp_pass F par' γ L e r x h hk)
        (I1OpStep.tB τ) j hj hn hoff
  have he := QUCore.erefDiff_core_exact g (fun _ => false) (QPRLT1.labL r.1.2.2.1) v τ ht hat
    (new_blind (F.D L) hBL hBS τ hoff)
  have hA : g.Atab τ =
      birthOp (F.Pr γ (QPRLT1.ofBox e x)) (QUP3.ZAy F par' γ L e r x k)
        (I1OpStep.tC τ) (I1OpStep.tB τ) :=
    I1VFrame.Atab_eq _ (F.D L) _ _ _ hBS τ
  rw [hA] at he
  have hz : (BHFibers.labels (clip L (I1OpStep.tB τ)) v).1 =
      (BHFibers.labels (clip L (I1OpStep.tB τ)) (QPRLT1.labL r.1.2.2.2)).1 := by
    funext i
    exact hin i.1 i.2
  have hs : (I1OpStep.sPart L (QPD7.Rj F par' γ L e r x k)).cell
      (I1OpStep.sCell (QPD7.Rj F par' γ L e r x k) (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k) τ) ⊆
      clip L (QFEtM4.qOf r τ).2.2 := hcell.le
  refine he.trans ?_
  erw [QUCore.tabΛ_eq_lam (hBL τ).2 (hBL τ).1 hs (fun i _ hi => hoff i hi), hz]
  rfl

theorem atBirth (hD : F.D L = QPDFull.Dfull L)
    (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x)
    (hk : k < QPT1Price.jOf F.par e)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    (hoff : ∀ i, i ∉ clip L (I1OpStep.tB τ) → (QPRLT1.labL r.1.2.2.1 : Config L) i = QPRLT1.labL r.1.2.2.2 i) :
    QABalance.atClock F par' γ e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x (k+1) =
      QACoreM4.lead F par' γ e r τ x := by
  exact atInside F par' γ e r x hD h hk τ (QPRLT1.labL r.1.2.2.2) (fun _ _ => rfl) hoff

theorem fe_last (hD : F.D L = QPDFull.Dfull L)
    (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x)
    (hM : QPT1Price.jOf F.par e = k + 1)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    (hoff : ∀ i, i ∉ clip L (I1OpStep.tB τ) → (QPRLT1.labL r.1.2.2.1 : Config L) i = QPRLT1.labL r.1.2.2.2 i) :
    QUT1Ref.Fe F par' γ L e r.1 x = QACoreM4.lead F par' γ e r τ x := by
  rw [← QUO2aRun.FeR_own]
  change QABalance.atClock F par' γ e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x (QPT1Price.jOf F.par e) = _
  rw [hM]
  exact atBirth F par' γ e r x hD h (by omega) τ hoff

end Local

end QALastBirth
