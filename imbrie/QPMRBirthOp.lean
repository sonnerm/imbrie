import imbrie.QPMR
import imbrie.I1QStep

/-! # QPMRBirthOp · the birth matrix is measurable along a presentation (MEASRUN, BIRTHOP) -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPMRBirthOp

open MBL PX PX.PW PX.RS

variable {L : ℕ} {Ω : Type}

/-- Assignment of a pending record on one partition: carried field by field. -/
theorem asgPendO {Pt : Partition L} {W W' : I1QOver.GOver L Pt} (x : I1QOver.RIsoO W W') {P P' : Params}
    (hb : P'.b = P.b) (C : PP.Iv) (q : W.gs.st.pend.idx) :
    AsgPend P' W'.gs C (x.ep q) ↔ AsgPend P W.gs C q := by
  unfold AsgPend GState.ori
  rw [x.pgr, hb, x.k, x.orig, x.glive, x.gI]

/-- Assignment of an atom reads only the roster: carried by a renaming. -/
theorem asgAtom_iff {Y Y' : GState L} (e : I1QRel.RIso Y Y') (B : PP.Iv) (j : Y.st.aIdx) :
    AsgAtom Y' B (e.ea j) ↔ AsgAtom Y B j := by
  obtain ⟨W', rfl⟩ := I1QOver.GOver.exists_eq e.part_eq
  obtain ⟨x, hea, -, -, -⟩ := I1QOver.RIso.exists_toO (W := I1QOver.GOver.of Y) (W' := W') e
  have h := I1QStep.asgAtom_iff x B j
  have h2 : AsgAtom W'.gs B (e.ea j) = AsgAtom W'.gs B (x.ea j) := by rw [hea]; rfl
  exact (iff_of_eq h2).trans h

/-- Assignment of a pending record reads only the roster and `b`. -/
theorem asgPend_iff {Y Y' : GState L} (e : I1QRel.RIso Y Y') {P P' : Params} (hb : P'.b = P.b)
    (C : PP.Iv) (q : Y.st.pend.idx) : AsgPend P' Y' C (e.ep q) ↔ AsgPend P Y C q := by
  obtain ⟨W', rfl⟩ := I1QOver.GOver.exists_eq e.part_eq
  obtain ⟨x, -, -, hep, -⟩ := I1QOver.RIso.exists_toO (W := I1QOver.GOver.of Y) (W' := W') e
  have h := asgPendO x hb C q
  have h2 : AsgPend P' W'.gs C (e.ep q) = AsgPend P' W'.gs C (x.ep q) := by rw [hep]; rfl
  exact (iff_of_eq h2).trans h

theorem birthOp_eq [MeasurableSpace Ω] {T : Set Ω} {Z : Ω → GState L} (p : QPMR.Pres T Z) (P₀ : PX.Params)
    {P : Ω → PX.Params} (hP : QPMR.RqVar P₀ P) (C B : PP.Iv) (x : T) :
    birthOp (P x) (Z x) C B =
      (∑ j : p.Y₀.st.aIdx, if AsgAtom p.Y₀ B j then ((Z x).st.atom ((p.e x).ea j)).op else 0) +
      ∑' q, if AsgPend P₀ p.Y₀ C q then ((Z x).st.pend.entry ((p.e x).ep q)).op else 0 := by
  have hb : (P x).b = P₀.b := by
    have := congrArg PX.Params.a (hP x)
    funext k
    simp only [PX.Params.b]
    exact congrFun this (k + 1)
  unfold birthOp
  congr 1
  · rw [Finset.sum_filter]
    refine (Fintype.sum_equiv (p.e x).ea _ _ fun j => ?_).symm
    simp only [asgAtom_iff (p.e x)]
  · rw [← (p.e x).ep.tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [asgPend_iff (p.e x) hb]

/-- **BIRTHOP.** The birth matrix is measurable along a presentation. -/
theorem birthOp (L : ℕ) : QPMR.BirthOpStmt L := by
  intro hT Ω _ T Z P₀ P hP p C B
  have hcongr : (fun x : T => PX.RS.birthOp (P x) (Z x) C B) = fun x : T =>
      (∑ j : p.Y₀.st.aIdx, if AsgAtom p.Y₀ B j then ((Z x).st.atom ((p.e x).ea j)).op else 0) +
      ∑' q, if AsgPend P₀ p.Y₀ C q then ((Z x).st.pend.entry ((p.e x).ep q)).op else 0 :=
    funext fun x => birthOp_eq p P₀ hP C B x
  rw [hcongr]
  refine QUGaugeBorel.EMeas.add ?_ ?_
  · intro a b
    simp only [Matrix.sum_apply]
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases h : AsgAtom p.Y₀ B j
    · simpa [h] using p.atom j a b
    · simp [h]
  · have := p.cP
    refine hT.1 _ fun q => ?_
    by_cases h : AsgPend P₀ p.Y₀ C q
    · simpa [h] using p.pend q
    · simpa [h] using QUGaugeBorel.emeas_const (0 : Op L)

end QPMRBirthOp
