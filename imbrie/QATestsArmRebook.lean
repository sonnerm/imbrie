import imbrie.QATestsArmProjection
import imbrie.QATestsArmBalance
import imbrie.QATestsTwin

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}
variable {X Y Z : Partition L} {E D G : Finset (Fin Y.n)}
    {U : Finset (Fin X.n)} {f g : Finset (Fin Y.n) → ℕ} {b p : ℕ}

def AtRelease (X Y : Partition L) (R : Finset (Fin X.n) → ℕ → Prop)
    (E D G : Finset (Fin Y.n)) (f g : Finset (Fin Y.n) → ℕ)
    (b : ℕ) (U : Finset (Fin X.n)) (p : ℕ) : Prop :=
  ArmBalance R (earlierZone X Y E) (earlierZone X Y D) (earlierZone X Y G)
    (f ∘ X.rebook Y) (g ∘ X.rebook Y) b U p

theorem side_rebook {R : Finset (Fin X.n) → ℕ → Prop} {R' : Finset (Fin Z.n) → ℕ → Prop}
    (h : X.Refines Z) (h' : Z.Refines Y)
    (hr : ∀ K ⊆ U, ∀ q ≥ b, R K q → R' (X.rebook Z K) q)
    (hs : SideBudget R (earlierZone X Y E) (earlierZone X Y G) (f ∘ X.rebook Y) b U p) :
    SideBudget R' (earlierZone Z Y E) (earlierZone Z Y G) (f ∘ Z.rebook Y) b
      (X.rebook Z U) p := by
  rcases hs with ⟨he,hf⟩ | ⟨K,hk,hm,he,q,hb,hq,hk'⟩
  · left
    constructor
    · rw [← earlier_inter h h',he,target_rebook h,Finset.image_empty]
    rw [Function.comp_apply,rebook_trans X h']
    exact hf
  refine Or.inr ⟨X.rebook Z K,X.rebook_mono Z hk,?_,?_,q,hb,hq,hr K hk q hb hk'⟩
  · rw [← earlier_inter h h',target_rebook h]
    exact hm.image _
  rw [← earlier_inter h h']
  exact X.rebook_mono Z he

theorem balance_rebook {R : Finset (Fin X.n) → ℕ → Prop} {R' : Finset (Fin Z.n) → ℕ → Prop}
    (h : X.Refines Z) (h' : Z.Refines Y)
    (hr : ∀ K ⊆ U, ∀ q ≥ b, R K q → R' (X.rebook Z K) q)
    (hs : AtRelease X Y R E D G f g b U p) :
    AtRelease Z Y R' E D G f g b (X.rebook Z U) p := by
  obtain ⟨l,r,hp,hl,hr'⟩ := hs
  exact ⟨l,r,hp,side_rebook h h' hr hl,side_rebook h h' hr hr'⟩

theorem earlier_self (E : Finset (Fin X.n)) : earlierZone X X E = E := by
  ext i
  rw [mem_earlierZone,target_unique (show X.cell i ⊆ X.cell i from Finset.Subset.refl _)]

theorem at_release_self {R : Finset (Fin X.n) → ℕ → Prop}
    {E D G : Finset (Fin X.n)} {f g : Finset (Fin X.n) → ℕ}
    (h : AtRelease X X R E D G f g b U p) :
    ArmBalance R E D G f g b U p := by
  have he : X.rebook X = id := funext (fun _ => X.rebook_self)
  simpa only [AtRelease,earlier_self,he,Function.comp_id] using h

end QATests
