import imbrie.QAEncoderProtectedLow
import imbrie.QAEncoderProtectedPermutation

/-! # A single change of frame transports all the small pending records -/

set_option autoImplicit false
noncomputable section
open MBL PX PX.PW

namespace QAProtected

variable {L : ℕ} {Y W : GState L} {P P' : Params} {m : ℕ}
  {D : Finset (Fin L) → Prop}

abbrev Rotation (L : ℕ) := Matrix.unitaryGroup (Config L) ℂ

def Transport (m : ℕ) (D : Finset (Fin L) → Prop) (E : I1RLDefs.LocIso (QUNear.UL L) Y W)
    (f : Reorder W) (U : Rotation L) : Prop :=
  f.Fixes m ∧ ∀ q : I1RLDefs.PSub (QUNear.UL L) Y, (Y.st.pend.entry q.1).grade < m →
    D (Y.st.part.phys (Y.st.pend.entry q.1).base) →
    (W.st.pend.entry (f.perm (E.ep q).1)).op = QPGauge.cj U (Y.st.pend.entry q.1).op

theorem old_index (hP : P.Valid) (hm : m ≤ P.ashell Y.st.k)
    (ho : ∀ i, m ≤ (Y.st.ord.entry i).grade) (π : I1WPass.Prim Y.st)
    (q : (FC.cpassC P Y π (QUNv.lF P Y)).st.pend.idx)
    (hq : ((FC.cpassC P Y π (QUNv.lF P Y)).st.pend.entry q).grade < m) :
    ∃ u : Y.st.pend.idx, q = Sum.inl (Sum.inl u) := by
  rw [QULocNF.grade_pendE] at hq
  generalize he : QULocNF.pendE P Y (QUNv.lF P Y) π q = v at hq
  rcases v with ((q'|i|w)|w)
  · exact ⟨q',(QULocNF.pendE P Y (QUNv.lF P Y) π).injective he⟩
  · exact False.elim ((Nat.not_lt_of_ge (ho i.1)) hq)
  · exact False.elim ((Nat.not_lt_of_ge
      (first_letter (fun u : Y.st.pend.idx => (Y.st.pend.entry u).grade) _
        (letters_min hP hm) w)) hq)
  · exact False.elim ((Nat.not_lt_of_ge
      (first_letter (fun i : QULocNF.SelN P Y.st => (Y.st.ord.entry i.1).grade) _
        (letters_min hP hm) w)) hq)

theorem Transport.pass (c : QUNv.PCtx P P' Y W) (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim W.st)
    (hP : P.Valid) (hm : m ≤ P.ashell Y.st.k)
    (ho : ∀ i, m ≤ (Y.st.ord.entry i).grade)
    {f : Reorder W} {U : Rotation L} (h : Transport m D c.e f U) :
    Transport m D (QUNv.passIsoN c π π') (f.pass P' π') U := by
  refine ⟨h.1.pass P' π',?_⟩
  rintro ⟨q,hq⟩ hl hd
  obtain ⟨u,rfl⟩ := old_index hP hm ho π q hl
  have he : ((QUNv.passIsoN c π π').ep ⟨Sum.inl (Sum.inl u),hq⟩).1 =
      Sum.inl (Sum.inl (QUNear.epU c.e c.hne c.hne' u)) := by
    apply (QULocNF.pendE P' W (QUNv.lF P' W) π').injective
    rw [QUNv.passIsoN_ep]
    rfl
  refine Eq.trans (congrArg (fun z => ((FC.cpassC P' W π' (QUNv.lF P' W)).st.pend.entry
    ((f.pass P' π').perm z)).op) he) ?_
  exact h.2 ⟨u,Finset.subset_univ _,c.hne u⟩ hl hd

theorem frame_update (A B U : Rotation L) (M : Op L) :
    QPGauge.cj B (QPGauge.cj U M) = QPGauge.cj (B * U * star A) (QPGauge.cj A M) := by
  rw [← QPGauge.cj_cj (B * U) (star A), QPGauge.cj_star_cj, QPGauge.cj_cj]

theorem Transport.step {E : I1RLDefs.LocIso (QUNear.UL L) Y W} {f : Reorder W} {U : Rotation L}
    (h : Transport m D E f U) (hD : ∀ V K, V ⊆ K → D K → D V)
    (hm : I1QNat.SameMeta P P') (hn : ∀ q, (Y.ori q).I.Nonempty) (hn' : ∀ q, (W.ori q).I.Nonempty)
    (R : PP.Reg) (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → Rotation L) (cn : I1OpStep.TIx L bs → Bool) :
    Transport m D (QUNear.stepIsoU hm E hn hn' R bs t t' cn) (f.step P' R bs t' cn)
      ((QUO2aRun.stepDataT P' W R bs t').Tall * U * star (QUO2aRun.stepDataT P Y R bs t).Tall) := by
  refine ⟨Reorder.Fixes.step f P' R bs t' h.1 cn,?_⟩
  intro v hv hd
  let q := v.1.1
  let A := (QUO2aRun.stepDataT P Y R bs t).Tall
  let B := (QUO2aRun.stepDataT P' W R bs t').Tall
  have hp : D (Y.st.part.phys (Y.st.pend.entry q).base) :=
    hD _ _ (Y.st.part.phys_subset_rebook (QUO2aRun.stepDataT P Y R bs t).part (Y.st.pend.entry q).base) hd
  let z : I1RLDefs.PSub (QUNear.UL L) Y := ⟨q,Finset.subset_univ _,hn q⟩
  change QPGauge.cj B (W.st.pend.entry (f.perm (E.ep z).1)).op =
    QPGauge.cj (B * U * star A) (QPGauge.cj A (Y.st.pend.entry q).op)
  rw [h.2 z hv hp]
  exact frame_update A B U _

end QAProtected
