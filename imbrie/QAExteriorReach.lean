import imbrie.QULrAsg

/-! # Read every item assigned to a guard meeting the strong-step box -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW PX.RS

namespace QAExterior

variable {L g d : ℕ} {P : PX.Params} {Z : GState L} {K V : Finset (Fin L)}
  {bs : List (PP.Iv × PP.Iv × PP.Iv)}

def Read (P : PX.Params) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (W V : Finset (Fin L)) : Prop :=
  ∀ c ∈ bs, (clip L c.2.1).Nonempty → I1RLStepAux.NearK W c → QPGLoc.AsgIn P V Z c.1 c.2.1

theorem read_of_margin (hlen : ∀ c ∈ bs, c.2.2.len ≤ g)
    (hbs : ∀ c ∈ bs, c.2.1.Sub c.2.2)
    (hm : QUGSep.Margin K V (3 * g)) (hi : I1RLRun.InterOK Z)
    (hd : QLPass.AllDiam d Z) (hdg : d ≤ 4 * g)
    (hg : ∀ τ : I1OpStep.TIx L bs, ∀ q, AsgPend P Z (I1OpStep.tC τ) q →
      Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L (I1OpStep.tB τ)) :
    Read P Z bs (QUGSep.nbhd K g) V := by
  rintro c hc hne ⟨y,hy⟩
  obtain ⟨hy1,hy2⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,hx,h1,h2⟩ := QUGSep.mem_nbhd.mp hy2
  have h3 := mem_clip.mp hy1
  have h4 := QUGSep.len_le (hlen c hc)
  have hr : QULr.ReachAtom (clip L c.2.2) V Z := by
    refine QULr.ReachAtom.of_diam ?_ hd
    intro u hu v hv1 hv2
    have := mem_clip.mp hu
    exact hm x hx v (by omega) (by omega)
  have hs : clip L c.2.2 ⊆ V := by
    intro u hu
    have := mem_clip.mp hu
    exact hm x hx u (by omega) (by omega)
  constructor
  · intro j hj
    obtain ⟨u,hu⟩ := (I1RLStep.asgAtom_iff Z c.2.1 j).mp hj
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hu
    exact hr.atom j ⟨u,Finset.mem_inter.mpr ⟨I1RLStep.aset_sub Z j ha,clip_mono (hbs c hc) hb⟩⟩
  · intro q hq _
    obtain ⟨i,he⟩ := List.mem_iff_get.mp hc
    subst c
    exact ⟨(QULr.pSupp_sub_of_g4 (hbs _ (List.get_mem _ i)) hi.1 hi.2
      (hg ⟨i,hne⟩ q hq)).trans hs,(hi.1.ival q).2⟩

end QAExterior
