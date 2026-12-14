import imbrie.QATailFold
import imbrie.QATailTransition
import imbrie.QATailProvenance

/-! # The compressed word has the same commutator fold at the actual labeled slots -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
variable {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
local notation "K₀" => strip (QPT2Cover.St F γ ω L j) a b

def Plain : QPBXTC.CEx L → Prop
  | .word _ s _ _ => ∀ A, s ≠ .leaf .ref A
  | _ => True

theorem Seed.Born.plain {c m : ℕ} {T : QUBxTree.AT} {e : QPBXTC.CEx L}
    (hw : Seed.Born F γ ω L j c m K T e)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) : Plain e := by
  cases hw with
  | ord hn w =>
    rw [QPBXTC.cwordEx,Plain]
    exact QRM7.cseedEx_noRef _ _ (QRM7.lj2_texCAt h hω L _).2 _
  | pend hn w _ =>
    rw [Seed.qExpr,Plain]
    exact (QRM7.lj2_texCAt h hω L _).2.pend _
  | zero hn z =>
    rw [Seed.zExpr,Plain,QPBXTC.cresEx]
    intro A he
    cases he

def SlotsClean : QPBXTC.CLEx L → Prop
  | .word _ S _ _ _ _ T _ _ _ => S = ∅ ∧ ∀ k, T k = ∅
  | .shell σ _ _ S _ _ _ _ _ T _ _ _ => S = σ.S ∧ ∀ k, T k = ∅
  | _ => True

theorem clean {e : QPBXTC.CEx L} (h : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e) (hp : Plain e) :
    SlotsClean τ := by
  cases e with
  | tex | leaf | res =>
    simp only [QPBXTC.labelingsC,List.mem_singleton] at h
    subst τ
    trivial
  | pinch | offd | conj =>
    simp only [QPBXTC.labelingsC,List.mem_flatMap,List.mem_map] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    trivial
  | note =>
    rw [QPBXTC.labelingsC] at h
    split at h
    · rw [List.mem_singleton] at h
      subst τ
      trivial
    · simp only [List.mem_flatMap,List.mem_map] at h
      obtain ⟨_,_,_,_,rfl⟩ := h
      trivial
  | word c s n sh =>
    simp only [QPBXTC.labelingsC,List.mem_flatMap,List.mem_map] at h
    obtain ⟨_,_,_,_,f,hf,rfl⟩ := h
    refine ⟨QRM7.w8d_kid_word cut c s n sh _ hp,fun k => ?_⟩
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp (QPBXT.mem_choices_iff hf k)
    obtain ⟨_,_,he⟩ := List.mem_map.mp hw
    change (f k).1.1 = ∅
    rw [← he]
    exact QRM7.w8d_kid_word cut c s n sh _ hp
  | shell =>
    simp only [QPBXTC.labelingsC,List.mem_flatMap,List.mem_map] at h
    obtain ⟨_,_,_,_,f,hf,rfl⟩ := h
    refine ⟨rfl,fun k => ?_⟩
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp (QPBXT.mem_choices_iff hf k)
    obtain ⟨_,_,he⟩ := List.mem_map.mp hw
    change (f k).1.1 = ∅
    rw [← he]
    rfl

variable {c : ℝ} {n : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin n → Finset (Fin L)} {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
    {O R : Finset ℕ} {D : Fin n → Finset ℕ} {Y : State L}

theorem word_eval (he : SlotsClean (.word c S z w s n T u v as)) :
    QPBXTC.CLEx.lEvalC (.word c S z w s n T u v as) =
      (c : ℂ) • QPBXMono.G (QPBXTC.CLEx.lEvalC s) (fun k => QPBXTC.CLEx.lEvalC (as k)) := by
  obtain ⟨rfl,h⟩ := he
  simp only [QPBXTC.CLEx.lEvalC,h,QRM7.w8_cmp_empty]

theorem word_signal (d : Barrier O a b)
    (seed : Signal Y a b R (QPBXTC.CLEx.lEvalC s)) (gens : ∀ k, Signal Y a b (D k) (QPBXTC.CLEx.lEvalC (as k)))
    (hseed : ∀ k, ∀ x ∈ R, x ∈ D k → x ∈ O)
    (hgen : ∀ j k, j ≠ k → ∀ x ∈ D j, x ∈ D k → x ∈ O)
    (he : SlotsClean (.word c S z w s n T u v as))
    (hn : QPBXTC.CLEx.lEvalC (.word c S z w s n T u v as) ≠ 0) :
    Pass Y a b (aggregate R D) (QPBXTC.CLEx.lEvalC (.word c S z w s n T u v as)) := by
  rw [word_eval he] at hn ⊢
  apply Pass.scale
  apply Signal.pass (Signal.fold d seed gens hseed hgen ?_)
  intro h
  exact hn (by rw [h,smul_zero])

end QATail
