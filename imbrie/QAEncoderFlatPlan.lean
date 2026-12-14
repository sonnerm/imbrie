import imbrie.QAEncoderFlatCell

/-! # Decoding the packed shadow

The packed monomial is a genuine labelling in the simpler plan that
marks only shell principals. Injectivity is inherited from the existing
decoder. The plan here is used only to prove that implication.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX

namespace QAEncoder.Flat
variable {L : ℕ} {cut : QPBXM.Note L → Bool} {a b : QPBXTC.CLEx L}

def plan (cut : QPBXM.Note L → Bool) : QPBXTC.PlanC L where
  cut := cut
  kidSites := fun e k => match e,k with
    | .shell σ .., 0 => σ.S
    | _, _ => ∅

private theorem choices_mem {α : Type} : ∀ {n : ℕ} {s : Fin n → List α} {f : Fin n → α},
    (∀ i, f i ∈ s i) → f ∈ QPBXW.choices n s
  | 0, _, f, _ => by
    rw [QPBXW.choices,List.mem_singleton]
    exact funext fun i => i.elim0
  | n+1, s, f, h => by
    rw [QPBXW.choices]
    refine List.mem_flatMap.mpr ⟨f 0,h _,List.mem_map.mpr
      ⟨fun i : Fin n => f i.succ,choices_mem (fun i => h i.succ),?_⟩⟩
    funext i; cases i using Fin.cases <;> rfl

theorem Same.left (h : Same cut a b) : a ∈ QPBXTC.labelingsC (plan cut) a.lforgetC := by
  induction h with
  | @blank e he => rw [QPBXTC.CLEx.lforgetC,he _ rfl,List.mem_singleton]
  | @unary k z z' a b hk hd hz _ ih =>
    cases k with
    | shell => exact False.elim hk
    | note d =>
      rw [QPBXTC.CLEx.lforgetC,QPBXTC.labelingsC,ite_eq_right (show ¬ (plan cut).cut d = true from by
        change ¬ cut d = true; rw [hd _ rfl]; decide)]
      exact List.mem_flatMap.mpr ⟨(z,z'),hz,List.mem_map.mpr ⟨a,ih,rfl⟩⟩
    | _ =>
      rw [QPBXTC.CLEx.lforgetC,QPBXTC.labelingsC]
      exact List.mem_flatMap.mpr ⟨(z,z'),hz,List.mem_map.mpr ⟨a,ih,rfl⟩⟩
  | @word c z₀ z₀' a _ m z z' as _ hz hs _ _ ih hh =>
    rw [QPBXTC.CLEx.lforgetC,QPBXTC.labelingsC]
    refine List.mem_flatMap.mpr ⟨(z₀,z₀'),hz,List.mem_flatMap.mpr ⟨a,ih,List.mem_map.mpr
      ⟨fun i => ((∅,z i,z' i),as i),choices_mem ?_,rfl⟩⟩⟩
    exact fun i => QPBXLabInj.mem_slotItems.mpr ⟨rfl,hs i,hh i⟩
  | @shell σ c κ z₀ z₀' _ _ a _ m nums z z' as _ hz _ hs _ _ ih hh =>
    rw [QPBXTC.CLEx.lforgetC,QPBXTC.labelingsC]
    refine List.mem_flatMap.mpr ⟨(z₀,z₀'),hz,List.mem_flatMap.mpr ⟨a,ih,List.mem_map.mpr
      ⟨fun i => ((∅,z i,z' i),as i),choices_mem ?_,rfl⟩⟩⟩
    exact fun i => QPBXLabInj.mem_slotItems.mpr ⟨rfl,hs i,hh i⟩

theorem Same.swap (h : Same cut a b) : Same cut b a := by
  induction h with
  | blank he => exact .blank he
  | unary hp hd hz _ ih => exact .unary hp hd hz ih
  | word hz hs _ _ ih hh => exact .word hz hs ih hh
  | shell hz hw hs _ _ ih hh => exact .shell hw hz hs ih hh

theorem Same.decode (h : Same cut a b) (pw : QREBRot.Wr) (hw : QREBRotC.WrOK pw)
    (p : ℕ → Config L) (v : QPT2Cat.KRow → ℝ) (s s' : QPBXT.SInfo L → QPT2Cat.KRow → Bool)
    (c : ℤ) (pv pv' : FH.BirthRec → Bool)
    (he : QREBRotC.toTermPC pw (cells a) p v s c pv (slim a).toL =
      QREBRotC.toTermPC pw (cells b) p v s' c pv' (slim b).toL) : a = b := by
  rw [← h.cells_eq] at he
  have hb := h.trim.swap.left
  rw [← h.trim.forget] at hb
  exact h.inj (QREBRotC.toTermPC_inj pw hw _ _ _ _ _ _ _ _ _ _ _ _ h.trim.left hb he)

end QAEncoder.Flat
