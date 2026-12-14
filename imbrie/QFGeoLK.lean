import imbrie.QFGeoHA
import imbrie.QRLEStep
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.I1RLStep
import imbrie.I1RLStepAux
import imbrie.I1RLStepIso
import imbrie.I1RPVal
import imbrie.QLPass
import imbrie.QLRun
import imbrie.QPRLCov
import imbrie.QPRLV2
import imbrie.QRLEStepAux
import imbrie.QUGCfStep
import imbrie.QULbSep
import imbrie.QUO2aRun
import imbrie.QUZcRun
import imbrie.QUZcStep

/-! # QFGeoLK · geo round 3: `QFGeoHA.LocStepStmtK` (the near-`K` step statement)

Log: `imbrie/QF_GEO_geo-r3-lk.md`. New file; no existing file edited.

Route: `QRLE.locStep` re-run at the SHRUNK filter box
`W0 = K ∪ ⋃ {guards of the births with nonempty block that meet K}` (instead of the filter box `W` carried by
`StepSt2Z.box`).  `W0 ⊆ W`, so the box facts `inV` come from `W`; the births (with nonempty block) near `W0` are
near `K` by the separation of guards (`GuardSepZ.sep`), so the rotation equality asked only near `K` suffices
(`nearFactorsT`); the tables inside `K` have guards in `W0` by construction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS

namespace QFGeoLK

open I1RLDefs I1RPVal QLRun I1OpStep QUO2aRun QUGCfStep
open PX.FH I1RLStepAux I1RLStep I1RLStepIso QLPass QPRLCov QPRLV2 QULb
open QRLE QUZ.C

variable {L : ℕ}

/-- The shrunk filter box: `K` together with the guards of the births (with nonempty block) that meet `K`. -/
def W0 (bs : List (PP.Iv × PP.Iv × PP.Iv)) (K : Finset (Fin L)) : Finset (Fin L) :=
  Finset.univ.filter fun y => y ∈ K ∨ ∃ τ : TIx L bs, NearK K (bs.get τ.1) ∧ y ∈ clip L (bs.get τ.1).2.2

theorem mem_W0 {bs : List (PP.Iv × PP.Iv × PP.Iv)} {K : Finset (Fin L)} {y : Fin L} :
    y ∈ W0 bs K ↔ y ∈ K ∨ ∃ τ : TIx L bs, NearK K (bs.get τ.1) ∧ y ∈ clip L (bs.get τ.1).2.2 := by
  unfold W0; simp

theorem K_sub_W0 (bs : List (PP.Iv × PP.Iv × PP.Iv)) (K : Finset (Fin L)) : K ⊆ W0 bs K :=
  fun _ h => mem_W0.2 (Or.inl h)

theorem guard_sub_W0 {bs : List (PP.Iv × PP.Iv × PP.Iv)} {K : Finset (Fin L)} {c : PP.Iv × PP.Iv × PP.Iv}
    (hc : c ∈ bs) (hB : (clip L c.2.1).Nonempty) (hn : NearK K c) : clip L c.2.2 ⊆ W0 bs K := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hc
  intro y hy
  exact mem_W0.2 (Or.inr ⟨⟨i, hB⟩, hn, hy⟩)

/-- The shrunk box is inside the filter box `W`. -/
theorem W0_sub {bs : List (PP.Iv × PP.Iv × PP.Iv)} {K W Kv : Finset (Fin L)} (hb : BoxOK bs K W Kv) :
    W0 bs K ⊆ W := by
  intro y hy
  rcases mem_W0.1 hy with h | ⟨τ, hn, hy⟩
  · exact hb.kw h
  · exact hb.inW _ (List.get_mem bs τ.1) hn hy

/-- **Separation**: a birth with nonempty block near the shrunk box is near `K`. -/
theorem nearK_of_nearW0 {P : PX.Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {V K : Finset (Fin L)}
    (gs : QUSv.GuardSepZ P Z bs V) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) (hn : NearK (W0 bs K) c) : NearK K c := by
  obtain ⟨y, hy⟩ := hn
  obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
  obtain ⟨i, rfl⟩ := List.get_of_mem hc
  rcases mem_W0.1 hy2 with h | ⟨τ', hn', hy'⟩
  · exact ⟨y, Finset.mem_inter.2 ⟨hy1, h⟩⟩
  · by_cases hτ : (⟨i, hB⟩ : TIx L bs) = τ'
    · subst hτ; exact hn'
    · exact (Finset.disjoint_left.1 (gs.sep ⟨i, hB⟩ τ' hτ) hy1 hy').elim

/-- The box facts of the shrunk box. -/
structure BoxK (bs : List (PP.Iv × PP.Iv × PP.Iv)) (K W Kv : Finset (Fin L)) : Prop where
  kw : K ⊆ W
  wv : W ⊆ Kv
  inW : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK K c → clip L c.2.2 ⊆ W
  inV : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ Kv

theorem boxK_W0 {bs : List (PP.Iv × PP.Iv × PP.Iv)} {K W Kv : Finset (Fin L)} (hb : BoxOK bs K W Kv) :
    BoxK bs K (W0 bs K) Kv :=
  ⟨K_sub_W0 bs K, (W0_sub hb).trans hb.wv, fun _ hc hB hn => guard_sub_W0 hc hB hn,
    fun c hc hn => hb.inV c hc (nearK_mono (W0_sub hb) hn)⟩

section Main
variable {P P' : Params} {D : RS.Diag L} {Z Z' : GState L}
  {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : CC} {K W Kv Zn Zn' : Finset (Fin L)}

/-- **`QUZ.C.nearStep_ofZ`** (same births, same cells) with the box `BoxK`: `inW` only at births with nonempty block. -/
theorem nearStepK (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs x x K)
    (ev : LocIso Kv Z Z') (hv : ValAgree ev)
    (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hKZ : Kv ⊆ Zn) (hKZ' : Kv ⊆ Zn')
    (gs : QUSv.GuardSepZ P Z bs Kv) (gs' : QUSv.GuardSepZ P' Z' bs Kv)
    (inj : Function.Injective (oCell (L := L) bs x)) (inj' : Function.Injective (oCell (L := L) bs x))
    (hb : BoxK bs K W Kv) :
    NearStepR (D := D) (D' := D) hy R R' W := by
  have hbq : P'.b Z'.st.k = P.b Z.st.k := QPGLoc.b_eq_of hy.ha ev.k_eq
  have hrot : (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P D Z) =
      (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P' D Z') := by
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨hcm, hcq⟩ := List.mem_filter.1 hc
    have hcq' : (clip L c.2.1).Nonempty ∧ NearK W c := by simpa using hcq
    have hG := hb.inV c hcm hcq'.2
    exact (oRot_congr D (QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono (gs.asg c hcm hcq'.1 hG) hG)
      (AsgIn.mono (gs'.asg c hcm hcq'.1 hG) hG)).symm)
  have hnearτ : ∀ τ : OTIdx (L := L) bs, (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K →
      clip L (oS τ) ⊆ W := by
    intro τ hj
    have hm := List.get_mem bs τ.1
    obtain ⟨s, hs⟩ := τ.2
    exact hb.inW _ hm τ.2 ⟨s, Finset.mem_inter.2 ⟨clip_mono (hy.a0 _ hm).2 hs,
      hj (Finset.mem_union_right _ hs)⟩⟩
  refine ⟨hb.kw, ⟨facs_commZ z hKZ gs hy.a0 hb.wv hb.inV R,
    facs_commZ z' hKZ' gs' hy.a0' hb.wv hb.inV R', ?_⟩, ?_, ?_⟩
  · refine (perm_facsZ z hKZ gs inj hy.a0 R hb.wv).trans ?_
    rw [hrot]
    exact (perm_facsZ z' hKZ' gs' inj' hy.a0' R' hb.wv).symm
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hG : clip L (oS τ) ⊆ Kv := (hnearτ τ hj).trans hb.wv
    have hg := tabE_get hy ⟨τ, hj⟩
    have hG' : clip L (bs.get (tabE hy ⟨τ, hj⟩).1.1).2.2 ⊆ Kv := by rw [hg]; exact hG
    have hm' : bs.get τ.1 ∈ bs := hg ▸ List.get_mem bs (tabE hy ⟨τ, hj⟩).1.1
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 hG
    have a2 := gs'.asg _ (List.get_mem bs (tabE hy ⟨τ, hj⟩).1.1) (tabE hy ⟨τ, hj⟩).1.2 hG'
    rw [atab_eqZ gs' hy.a0' R' (tabE hy ⟨τ, hj⟩).1 a2, atab_eqZ gs hy.a0 R τ a1]
    show birthOp P' Z' (bs.get (tabE hy ⟨τ, hj⟩).1.1).1 (bs.get (tabE hy ⟨τ, hj⟩).1.1).2.1 =
      birthOp P Z (bs.get τ.1).1 (bs.get τ.1).2.1
    rw [hg]
    exact QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono a1 hG) (AsgIn.mono (gs'.asg _ hm' τ.2 hG) hG)
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hSW := hnearτ τ hj
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 (hSW.trans hb.wv)
    rw [atab_eqZ gs hy.a0 R τ a1]
    have hi := QUSv.asg_items P Z z hKZ (AsgIn.mono a1 hSW) (Or.inl hb.wv)
    exact QUSv.birthOp_suppG P Z hi.1 hi.2

end Main

theorem stepLocTZ2K (D : RS.Diag L) {P P' : Params} {Z Z' : GState L} {R : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {rot rot' : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ}
    (cm cm' : (PP.Iv × PP.Iv × PP.Iv) → Bool) {K Kv Zn Zn' : Finset (Fin L)} (hK : K ⊆ Kv) (hPa : P'.a = P.a)
    (h : LocEq Kv Z Z') (i1 : I1RLRun.InterOK Z) (i2 : I1RLRun.InterOK Z')
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : QUZ.C.StepSt2Z P P' Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K Kv Zn Zn')
    (hs : RotSupp rot bs Kv) (hs' : RotSupp rot' bs Kv)
    (heq : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK K c → rot c = rot' c)
    (hcm : ∀ τ : TIx L bs, NearK K (bs.get τ.1) →
      cm (bs.get τ.1) = cm' (bs.get τ.1) ∨
        ((cm (bs.get τ.1) = false → RunCanon (gT P Z R bs rot) τ) ∧
          (cm' (bs.get τ.1) = false → RunCanon (gT P' Z' R bs rot') τ))) :
    LocEq K (OutT P Z R bs rot cm) (OutT P' Z' R bs rot' cm') := by
  obtain ⟨e, hv⟩ := h
  have hy : Hyp P P' Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K :=
    { ha := hPa, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  obtain ⟨W, hW, hsep⟩ : ∃ W, BoxK bs K W Kv ∧
      (∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK W c → NearK K c) := by
    obtain ⟨W1, hW1⟩ := hst.box
    exact ⟨W0 bs K, boxK_W0 hW1, fun c hc hB hn => nearK_of_nearW0 hst.gs hc hB hn⟩
  have hKZ : K ⊆ Zn := hK.trans hst.hV
  have hns := nearStepK (D := D) R R hy e hv hst.z hst.z' hst.hV hst.hV' hst.gs hst.gs'
    hst.inj hst.inj hW
  have hfac0 := nearFactorsT (P := P) (Z := Z) (Z' := Z') (R := R) (rot := rot) (rot' := rot') hW.wv hW.inV hs hs'
    hst.gs.sep hst.inj (fun c hc hB hn => heq c hc hB (hsep c hc hB hn))
  have hfac : NearFactorsR W (gT P Z R bs rot).toStrongData (gT P' Z' R bs rot').toStrongData :=
    ⟨hfac0.comm, hfac0.comm', hfac0.perm⟩
  have hsplit := nearSplit_of_factorsR hfac
  have hsplit' : NearSplit W (withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall
      (withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall := hsplit
  have hconj : ∀ F : Op L, MFI.SupportedOn K F →
      ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) * F *
          star ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) * F *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) :=
    fun F hF => conj_of_nearSplit hsplit' (supp_mono hF hW.kw)
  refine (congrArg₂ (LocEq K) (outT_eq P D Z R bs rot cm) (outT_eq P' D Z' R bs rot' cm')).mpr
    ⟨isoReval (stepIso (D := D) (D' := D) R R hy (e.mono hK)) _ _ _ _ _ _ _ _,
      valAgree_reval _ _ _ _ _ _ _ _ _ ?_ ?_ ?_⟩
  · rintro ⟨j | τ, hj⟩
    · exact hv.atom ⟨j.1, (aSupp_sub_newA (FH.Reg.cc R) Z j.1).trans (hj.trans hK)⟩
    · have hg := tabE_get hy ⟨τ, hj⟩
      have ha : (FH.opData P' D Z' bs (FH.Reg.cc R) R).Atab (tabE hy ⟨τ, hj⟩).1 =
          (FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ := hns.atab τ hj
      have hsupp : MFI.SupportedOn W ((FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ) :=
        hns.atab_supp τ hj
      have hT : (FH.opData P' D Z' bs (FH.Reg.cc R) R).tCore (tabE hy ⟨τ, hj⟩).1 =
          (FH.opData P D Z bs (FH.Reg.cc R) R).tCore τ := by
        show clip L (bs.get (tabE hy ⟨τ, hj⟩).1.1).2.1 = clip L (bs.get τ.1).2.1
        rw [hg]
      have hF : (withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Ftab
            (tabE hy ⟨τ, hj⟩).1 =
          (withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Ftab τ := by
        refine (Ftab_withT _ _ _).trans (Eq.trans ?_ (Ftab_withT _ _ _).symm)
        refine (congrArg (fun A : Op L =>
          ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) * A *
            star ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L))
          ha).trans ?_
        exact conj_of_nearSplit hsplit' hsupp
      have hjB : clip L (bs.get τ.1).2.1 ⊆ K := fun s hs => hj (Finset.mem_union_right _ hs)
      obtain ⟨s0, hs0⟩ := τ.2
      have hnK : NearK K (bs.get τ.1) :=
        ⟨s0, Finset.mem_inter.2 ⟨clip_mono (ha0 _ (List.get_mem bs τ.1)).2 hs0, hjB hs0⟩⟩
      have hmode := hcm τ hnK
      show cond (cm' (bs.get (tabE hy ⟨τ, hj⟩).1.1))
          (canonTab ((FH.opData P' D Z' bs (FH.Reg.cc R) R).tCore (tabE hy ⟨τ, hj⟩).1)
            ((FH.opData P' D Z' bs (FH.Reg.cc R) R).Atab (tabE hy ⟨τ, hj⟩).1))
          ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Ftab (tabE hy ⟨τ, hj⟩).1) =
        cond (cm (bs.get τ.1))
          (canonTab ((FH.opData P D Z bs (FH.Reg.cc R) R).tCore τ)
            ((FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ))
          ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Ftab τ)
      rw [hg, hT, ha, hF]
      refine cond_mode _ _ _ _ ?_
      have hnK' : NearK K (bs.get (tabE hy ⟨τ, hj⟩).1.1) := by rw [hg]; exact hnK
      have hmode' := hcm _ hnK'
      rw [hg] at hmode'
      rcases hmode with hm | ⟨h1, _⟩
      · exact Or.inl hm.symm
      · rcases hmode' with hm' | ⟨_, h2⟩
        · exact Or.inl hm'.symm
        · refine Or.inr ⟨fun hf => ?_, fun hf => ?_⟩
          · exact runCanon_withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T τ (h1 hf)
          · have h3 := runCanon_withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T
              (tabE hy ⟨τ, hj⟩).1 (h2 hf)
            exact hF.symm.trans (h3.trans (congrArg₂ canonTab hT ha))
  · rintro ⟨i | r, hi⟩
    · have hi1 : oSupp Z i ⊆ Kv := (oSupp_sub_newO (FH.Reg.cc R) Z i).trans (hi.trans hK)
      have hi2 : oSupp Z i ⊆ K := (oSupp_sub_newO (FH.Reg.cc R) Z i).trans hi
      show ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) *
          (Z'.st.ord.entry (e.eo ⟨i, hi1⟩).1).op *
          star ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
          (Z.st.ord.entry i).op *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
      rw [hv.ord ⟨i, hi1⟩]
      have hb : Z.st.part.phys (Z.st.ord.entry i).book ⊆ K := (Finset.subset_insert _ _).trans hi2
      exact hconj _ (supp_mono (hst.z.ordIn i (hb.trans hKZ)) hb)
    · have hr := pSub_of_newR hy.p2 hy.bb r.1 hi
      have hr1 : pSupp Z r.1 ⊆ Kv ∧ (Z.ori r.1).I.Nonempty := ⟨hr.1.trans hK, hr.2⟩
      show ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) *
          (Z'.st.pend.entry (e.ep ⟨r.1, hr1⟩).1).op *
          star ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
          (Z.st.pend.entry r.1).op *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
      rw [hv.pend ⟨r.1, hr1⟩]
      have hb : Z.st.part.phys (Z.st.pend.entry r.1).base ⊆ K := (base_sub_pSupp Z r.1).trans hr.1
      exact hconj _ (supp_mono (hst.z.pendIn r.1 (hb.trans hKZ)) hb)
  · intro s
    have hs1 : pSupp Z s.1.1 ⊆ K := (pSupp_sub_newP (FH.Reg.cc R) Z s.1.1).trans s.2.1
    have hs2 : pSupp Z s.1.1 ⊆ Kv ∧ (Z.ori s.1.1).I.Nonempty := ⟨hs1.trans hK, s.2.2⟩
    show ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) *
        (Z'.st.pend.entry (e.ep ⟨s.1.1, hs2⟩).1).op *
        star ((withT (FH.opData P' D Z' bs (FH.Reg.cc R) R) (gT P' Z' R bs rot').T).Tall : Op L) =
      ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
        (Z.st.pend.entry s.1.1).op *
        star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
    rw [hv.pend ⟨s.1.1, hs2⟩]
    have hb : Z.st.part.phys (Z.st.pend.entry s.1.1).base ⊆ K := (base_sub_pSupp Z s.1.1).trans hs1
    exact hconj _ (supp_mono (hst.z.pendIn s.1.1 (hb.trans hKZ)) hb)

/-- **STEP, near-`K` form (proved).** -/
theorem locStepK : QFGeoHA.LocStepStmtK := by
  intro L P P' c Z Z' F bs rot rot' cm cm' K Kv Zn Zn' hP hK hY i1 i2 ha0 hst hs hs' heq hcm
  have hPa : P'.a = P.a := congrArg (fun Q : PX.Params => Q.a) (a₁ := { P' with rq := P.rq }) (a₂ := P) hP
  have hloc := stepLocTZ2K (RS.Diag.spectral L) cm cm' hK hPa hY.1 i1 i2 ha0 hst hs hs' heq hcm
  refine ⟨?_, ?_⟩
  · exact QPLR.locEq_trans (QPLR.locEq_stripW _ _)
      (QPLR.locEq_trans hloc (QPLR.locEq_stripW _ _).symm)
  · refine cellGt_opStepT hK hY ?_
    intro τ hτ
    obtain ⟨s0, hs0⟩ := τ.2
    have hmem : (clip L (bs.get τ.1).2.1).min' ⟨s0, hs0⟩ ∈
        (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) :=
      (sPart L (cc (commitBs c F bs))).mem_cellOf _
    have hB := Finset.min'_mem (clip L (bs.get τ.1).2.1) ⟨s0, hs0⟩
    have hnK : I1RLStepAux.NearK K (bs.get τ.1) :=
      ⟨_, Finset.mem_inter.2 ⟨clip_mono (ha0 _ (List.get_mem bs τ.1)).2 hB, hτ hmem⟩⟩
    exact heq _ (List.get_mem bs τ.1) ⟨s0, hs0⟩ hnK

end QFGeoLK
