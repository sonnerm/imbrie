import imbrie.QAExteriorReach
import imbrie.QUGCfStep

/-! # Strong step at an exterior interval

This specializes QRLEStep to two runs in the same mode. The items assigned
to a nearby birth can be read in the larger pass box. Only the operator
needs to act inside the guard. BirthSep gives the exact assigned sum.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS

namespace QAExterior

variable {L : ℕ}

structure StrongSide (P : PX.Params) (Z : GState L) (R : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (W Kv : Finset (Fin L)) : Prop where
  sinv : I1MPass.SInv Z.st
  sep : I1VFrame.BirthSep P Z R bs
  read : Read P Z bs W Kv
  supp : ∀ τ : I1OpStep.TIx L bs, MFI.SupportedOn (clip L (I1VCompose.tS τ))
    (birthOp P Z (I1OpStep.tC τ) (I1OpStep.tB τ))

theorem table {P : PX.Params} {Z : GState L} {R : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (D : RS.Diag L)
    (h : I1VFrame.BirthSep P Z R bs) (τ : I1OpStep.TIx L bs) :
    (FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ = birthOp P Z (I1OpStep.tC τ) (I1OpStep.tB τ) :=
  I1VFrame.Atab_eq P D Z R bs h τ

theorem strong_values (D : RS.Diag L) {P P' : Params} {Z Z' : GState L} {R : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {rot rot' : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ}
    (cm : (PP.Iv × PP.Iv × PP.Iv) → Bool) {K Kv W : Finset (Fin L)} (hK : K ⊆ Kv) (hPa : P'.a = P.a)
    (h : QLRun.LocEq Kv Z Z') (i1 : I1RLRun.InterOK Z) (i2 : I1RLRun.InterOK Z')
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hW : QPRLV2.BoxOK bs K W Kv)
    (hsep : ∀ τ τ' : I1OpStep.TIx L bs, τ ≠ τ' →
      Disjoint (clip L (I1VCompose.tS τ)) (clip L (I1VCompose.tS τ')))
    (a : StrongSide P Z R bs W Kv) (a' : StrongSide P' Z' R bs W Kv)
    (hs : QUGCfStep.RotSupp rot bs Kv) (hs' : QUGCfStep.RotSupp rot' bs Kv)
    (heq : ∀ c ∈ bs, (clip L c.2.1).Nonempty → I1RLStepAux.NearK W c → rot c = rot' c) :
    QLRun.LocEq K (QUGCfStep.OutT P Z R bs rot cm) (QUGCfStep.OutT P' Z' R bs rot' cm) := by
  obtain ⟨e, hv⟩ := h
  have hy : I1RLStep.Hyp P P' Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K :=
    { ha := hPa, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  have hinj : Function.Injective (FH.oCell (L := L) bs (FH.Reg.cc R)) :=
    fun i j => a.sep.cell_inj i j
  have hfac0 := QUGCfStep.nearFactorsT (P := P) (Z := Z) (Z' := Z') (R := R) (rot := rot) (rot' := rot')
    hW.wv hW.inV hs hs' hsep hinj heq
  have hsplit := QULb.nearSplit_of_factorsR hfac0
  have tall_eq : ∀ {Z₀ : GState L} {s₁ s₂ : StrongData Z₀.inter},
      s₁.part = s₂.part → HEq s₁.T s₂.T → s₁.Tall = s₂.Tall := by
    intro Z₀ s₁ s₂ hp hT
    cases s₁; cases s₂; dsimp only at hp hT
    subst hp; subst hT; rfl
  let d := FH.opData P D Z bs (FH.Reg.cc R) R
  let d' := FH.opData P' D Z' bs (FH.Reg.cc R) R
  let T := (QUGCfStep.gT P Z R bs rot).T
  let T' := (QUGCfStep.gT P' Z' R bs rot').T
  have hsplit' : QPRLCov.NearSplit W (QUGCfStep.withT d T).Tall (QUGCfStep.withT d' T').Tall := by
    rw [tall_eq (s₁ := (QUGCfStep.withT d T).toStrongData) (s₂ := (QUGCfStep.gT P Z R bs rot).toStrongData) rfl HEq.rfl,
        tall_eq (s₁ := (QUGCfStep.withT d' T').toStrongData) (s₂ := (QUGCfStep.gT P Z' R bs rot').toStrongData) rfl HEq.rfl]
    exact hsplit
  have hconj : ∀ F : Op L, MFI.SupportedOn K F →
      ((QUGCfStep.withT d' T').Tall : Op L) * F * star ((QUGCfStep.withT d' T').Tall : Op L) =
        ((QUGCfStep.withT d T).Tall : Op L) * F * star ((QUGCfStep.withT d T).Tall : Op L) :=
    fun F hF => QPRLCov.conj_of_nearSplit hsplit' (QLPass.supp_mono hF hW.kw)
  refine (congrArg₂ (QLRun.LocEq K) (QUGCfStep.outT_eq P D Z R bs rot cm)
      (QUGCfStep.outT_eq P' D Z' R bs rot' cm)).mpr
    ⟨QUGCfStep.isoReval (I1RLStepIso.stepIso (D := D) (D' := D) R R hy (e.mono hK)) _ _ _ _ _ _ _ _,
      QUGCfStep.valAgree_reval _ _ _ _ _ _ _ _ _ ?_ ?_ ?_⟩
  · rintro ⟨j | τ, hj⟩
    · exact hv.atom ⟨j.1, (I1RLStepIso.aSupp_sub_newA (FH.Reg.cc R) Z j.1).trans (hj.trans hK)⟩
    · have hg := I1RLStep.tabE_get hy ⟨τ, hj⟩
      have hq : bs.get τ.1 ∈ bs := List.get_mem _ _
      have hn : I1RLStepAux.NearK K (bs.get τ.1) := by
        obtain ⟨s,hs0⟩ := τ.2
        exact ⟨s,Finset.mem_inter.mpr ⟨clip_mono (ha0 _ hq).2 hs0,hj (Finset.mem_union_right _ hs0)⟩⟩
      have hnW := QPRLV2.nearK_mono hW.kw hn
      have hb := QPGLoc.b_eq_of (Z := Z) (Z' := Z') hPa e.k_eq
      have he := QPGLoc.birthOp_eq e hv hb (a.read _ hq τ.2 hnW) (a'.read _ hq τ.2 hnW)
      have ha : d'.Atab (I1RLStep.tabE hy ⟨τ, hj⟩).1 = d.Atab τ := by
        refine (table D a'.sep (I1RLStep.tabE hy ⟨τ, hj⟩).1).trans (Eq.trans ?_ (table D a.sep τ).symm)
        unfold I1OpStep.tC I1OpStep.tB
        rw [hg]
        exact he
      have hsupp : MFI.SupportedOn W (d.Atab τ) := by
        rw [table D a.sep τ]
        exact QLPass.supp_mono (a.supp τ) (hW.inW _ hq hn)
      have hT : d'.tCore (I1RLStep.tabE hy ⟨τ, hj⟩).1 = d.tCore τ := by
        show clip L (bs.get (I1RLStep.tabE hy ⟨τ, hj⟩).1.1).2.1 = clip L (bs.get τ.1).2.1
        rw [hg]
      have hF : (QUGCfStep.withT d' T').Ftab (I1RLStep.tabE hy ⟨τ, hj⟩).1 =
          (QUGCfStep.withT d T).Ftab τ := by
        refine (QUGCfStep.Ftab_withT _ _ _).trans (Eq.trans ?_ (QUGCfStep.Ftab_withT _ _ _).symm)
        refine (congrArg (fun A : Op L =>
          ((QUGCfStep.withT d' T').Tall : Op L) * A * star ((QUGCfStep.withT d' T').Tall : Op L))
          ha).trans ?_
        exact QPRLCov.conj_of_nearSplit hsplit' hsupp
      show cond (cm (bs.get (I1RLStep.tabE hy ⟨τ, hj⟩).1.1))
          (QUO2aRun.canonTab (d'.tCore (I1RLStep.tabE hy ⟨τ, hj⟩).1) (d'.Atab (I1RLStep.tabE hy ⟨τ, hj⟩).1))
          ((QUGCfStep.withT d' T').Ftab (I1RLStep.tabE hy ⟨τ, hj⟩).1) =
        cond (cm (bs.get τ.1))
          (QUO2aRun.canonTab (d.tCore τ) (d.Atab τ))
          ((QUGCfStep.withT d T).Ftab τ)
      rw [hg, hT, ha, hF]
  · rintro ⟨i | r, hi⟩
    · have hi1 : I1RLDefs.oSupp Z i ⊆ Kv := (I1RLStepIso.oSupp_sub_newO (FH.Reg.cc R) Z i).trans (hi.trans hK)
      have hi2 : I1RLDefs.oSupp Z i ⊆ K := (I1RLStepIso.oSupp_sub_newO (FH.Reg.cc R) Z i).trans hi
      have hord : (Z'.st.ord.entry ((e.mono hK).eo ⟨i, hi2⟩).1).op = (Z.st.ord.entry i).op :=
        hv.ord ⟨i, hi1⟩
      have hb : Z.st.part.phys (Z.st.ord.entry i).book ⊆ K := (Finset.subset_insert _ _).trans hi2
      exact (congrArg (fun A => ((QUGCfStep.withT d' T').Tall : Op L) * A *
        star ((QUGCfStep.withT d' T').Tall : Op L)) hord).trans
        (hconj _ (QLPass.supp_mono (a.sinv.ord i).1 hb))
    · have hr := I1RLStepIso.pSub_of_newR hy.p2 hy.bb r.1 hi
      have hr1 : I1RLDefs.pSupp Z r.1 ⊆ Kv ∧ (Z.ori r.1).I.Nonempty := ⟨hr.1.trans hK, hr.2⟩
      have hpend : (Z'.st.pend.entry ((e.mono hK).ep ⟨r.1, hr⟩).1).op = (Z.st.pend.entry r.1).op :=
        hv.pend ⟨r.1, hr1⟩
      have hb : Z.st.part.phys (Z.st.pend.entry r.1).base ⊆ K := (I1RLDefs.base_sub_pSupp Z r.1).trans hr.1
      exact (congrArg (fun A => ((QUGCfStep.withT d' T').Tall : Op L) * A *
        star ((QUGCfStep.withT d' T').Tall : Op L)) hpend).trans
        (hconj _ (QLPass.supp_mono (a.sinv.pend r.1).1 hb))
  · intro s
    have hs1 : I1RLDefs.pSupp Z s.1.1 ⊆ K := (I1RLStepIso.pSupp_sub_newP (FH.Reg.cc R) Z s.1.1).trans s.2.1
    have hs2 : I1RLDefs.pSupp Z s.1.1 ⊆ Kv ∧ (Z.ori s.1.1).I.Nonempty := ⟨hs1.trans hK, s.2.2⟩
    have hpend : (Z'.st.pend.entry ((e.mono hK).ep ⟨s.1.1, ⟨hs1, s.2.2⟩⟩).1).op =
        (Z.st.pend.entry s.1.1).op := hv.pend ⟨s.1.1, hs2⟩
    have hb : Z.st.part.phys (Z.st.pend.entry s.1.1).base ⊆ K := (I1RLDefs.base_sub_pSupp Z s.1.1).trans hs1
    exact (congrArg (fun A => ((QUGCfStep.withT d' T').Tall : Op L) * A *
      star ((QUGCfStep.withT d' T').Tall : Op L)) hpend).trans
      (hconj _ (QLPass.supp_mono (a.sinv.pend s.1.1).1 hb))

end QAExterior
