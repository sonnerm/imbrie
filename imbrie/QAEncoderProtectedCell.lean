import imbrie.QPS2JLoc
import imbrie.I1OpStep
import imbrie.QUO2aRun

/-! # Cancelling the common cells of two strong steps -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW I1OpStep QUO2aRun
namespace QAProtected.Prices

variable {L : ℕ} {V : Finset (Fin L)} {X : Op L}

theorem support_products (hx : MFI.SupportedOn V X) :
    ∀ {n : ℕ} (f g : Fin n → Op L),
    (∀ i j, i ≠ j → Commute (f i) (f j)) →
    (∀ i j, i ≠ j → Commute (g i) (g j)) →
    (∀ i, (MFI.SupportedOn V (f i) ∧ MFI.SupportedOn V (g i)) ∨
      (f i = g i ∧ Commute (g i) X ∧ g i * star (g i) = 1)) →
    MFI.SupportedOn V ((List.ofFn f).prod * X * star (List.ofFn g).prod)
  | 0,_,_,_,_,_ => by
      simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mul, star_one, Matrix.mul_one]
      exact hx
  | n+1,f,g,hf,hg,h => by
    have ih := support_products hx (fun j : Fin n => f j.succ) (fun j => g j.succ)
      (fun i j hij => hf _ _ (fun he => hij (Fin.succ_injective _ he)))
      (fun i j hij => hg _ _ (fun he => hij (Fin.succ_injective _ he))) (fun j => h j.succ)
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    rcases h 0 with ⟨hf0,hg0⟩|⟨he,hc,hu⟩
    · rw [star_mul,Matrix.mul_assoc (f 0),← Matrix.mul_assoc _ _ (star (g 0)),
        Matrix.mul_assoc (f 0)]
      exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hf0 ih)
        (IntervalAverage.SupportedOn.star' hg0)
    · have cf : Commute (f 0) (List.ofFn fun j : Fin n => f j.succ).prod := by
        refine Commute.list_prod_right _ _ fun a ha => ?_
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
        exact hf _ _ (Fin.succ_ne_zero _).symm
      have cg : Commute (g 0) (List.ofFn fun j : Fin n => g j.succ).prod := by
        refine Commute.list_prod_right _ _ fun a ha => ?_
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
        exact hg _ _ (Fin.succ_ne_zero _).symm
      rw [cf.eq,cg.eq,he,star_mul,Matrix.mul_assoc _ (g 0) X,hc.eq,
        ← Matrix.mul_assoc _ X,← Matrix.mul_assoc,Matrix.mul_assoc _ (g 0),hu,Matrix.mul_one]
      exact ih

variable {R : PP.Reg} {bs : List Trip} {Y Y' : GState L} {P : Params}
    {A B : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ}

theorem supported_tall (hx : MFI.SupportedOn V X)
    (ha : ∀ ν : TIx L bs, MFI.SupportedOn ((sPart L R).cell (sCell R bs ν)) (A ν.1 : Op L))
    (hb : ∀ ν : TIx L bs, MFI.SupportedOn ((sPart L R).cell (sCell R bs ν)) (B ν.1 : Op L))
    (h : ∀ ν : TIx L bs, (sPart L R).cell (sCell R bs ν) ⊆ V ∨
      (A ν.1 = B ν.1 ∧ Commute (B ν.1 : Op L) X)) :
    MFI.SupportedOn V (((stepDataT P Y R bs A).Tall : Op L) * X *
      star ((stepDataT P Y' R bs B).Tall : Op L)) := by
  rw [QUP5.tall_val,QUP5.tall_val]
  refine support_products hx _ _ (fun i j hij => ?_) (fun i j hij => ?_) (fun i => ?_)
  · exact BoundedMBL.commute_supported_disjoint (QPS2.cellT_supp R bs A ha i)
      (QPS2.cellT_supp R bs A ha j) ((sPart L R).cell_disjoint hij)
  · exact BoundedMBL.commute_supported_disjoint (QPS2.cellT_supp R bs B hb i)
      (QPS2.cellT_supp R bs B hb j) ((sPart L R).cell_disjoint hij)
  · by_cases hi : ∃ ν : TIx L bs, sCell R bs ν = i
    · have hh := h hi.choose
      rcases hh with hin|⟨he,hc⟩
      · rw [hi.choose_spec] at hin
        exact Or.inl ⟨QPD8b.supp_mono (QPS2.cellT_supp R bs A ha i) hin,
          QPD8b.supp_mono (QPS2.cellT_supp R bs B hb i) hin⟩
      · right
        simp only [stepStrongT,dite_eq_left hi]
        exact ⟨congrArg Subtype.val he,hc,Unitary.mul_star_self_of_mem (B _).2⟩
    · left
      simp only [stepStrongT,dite_eq_right hi]
      exact ⟨QPD8b.supp_one _,QPD8b.supp_one _⟩

end QAProtected.Prices
