import imbrie.QATailKill

/-! # Recover the exact host shell at any exposed connector frame -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail

variable {L : ℕ} {τ : QPBXTC.CLEx L} {fs : List (QFClsTrS.Frame L)}

variable {t : QUBxTree.AT} {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j c m : ℕ} {K : Finset (Fin L)}

def Host (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (t : QUBxTree.AT) (e : QPBXTC.CEx L) : Prop :=
  ∃ n < j, ∃ a : Weak.AccIx (F.Pr γ ω) (QPT2Cover.St F γ ω L n),
    e = QPBXTC.cshellEx (F.Pr γ ω) n (QPBXTC.texCAt F γ ω L n) a ∧
    ∃ r, t = Seed.Head (QUBxTree.genOf (F.Pr γ ω) (QUBxTree.runTrees F γ ω L n) a) r

theorem Aligned.last {f : QFClsTrS.Frame L}
    (h : Aligned (Seed.Born F γ ω L j c m K) t (QPBXTC.CLEx.lforgetC (f.plug τ)))
    (hl : Live t) : ∃ y, QUY1Tree.sub t (offset f) = some y ∧
      (Seed.TF (Seed.Born F γ ω L j c m K) y (QPBXTC.CLEx.lforgetC τ) ∨
        Host F γ ω L j y (QPBXTC.CLEx.lforgetC τ)) := by
  cases f with
  | un k =>
    cases k <;> simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h <;> rcases h with h|⟨l,h⟩ <;>
      cases h <;> first | exact False.elim (leaf_dead hl) | exact ⟨_,rfl,.inl (by assumption)⟩
  | wseed =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h with
      | leaf => exact False.elim (leaf_dead hl)
      | word hs _ _ => exact ⟨_,rfl,.inl hs⟩
    · cases h
  | wgen _ _ _ _ _ _ _ _ _ _ k =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h with
      | leaf => exact False.elim (leaf_dead hl)
      | word _ _ hw =>
        obtain ⟨n,hn,_,a,he,r,hr⟩ := hw.gens k
        simp only [Function.update_self] at he
        exact ⟨_,hr,.inr ⟨n,hn,a,he,r,rfl⟩⟩
    · cases h
  | sprin =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h
      exact False.elim (leaf_dead hl)
    · cases h with
      | cons hp _ _ => exact ⟨_,rfl,.inl hp⟩
  | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h
      exact False.elim (leaf_dead hl)
    · cases h with
      | cons _ hc _ =>
        obtain ⟨y,hy,ha⟩ := connector_at hc k
        simp only [Function.update_self] at ha
        exact ⟨y,hy,.inl ha⟩


variable {i : (QPT2Cover.St F γ ω L j).ord.idx} {σ : QPBXT.SInfo L} {q : List ℕ}
    {b : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {cut : QPBXM.Note L → Bool}
local notation "T₀" => QPBXY.rootT F γ L ω j i

theorem Trail.host {p : List ℕ} {A : QPBXTC.CLEx L}
    (d : Trail F γ ω L j i b τ σ q K)
    (hq : q = steps fs ++ p)
    (hv : QFClsTrS.plugAll fs A ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    {ν : QPBXT.SInfo L} {a : ℝ} {κ : Config L → Config L → ℝ} {s : QPBXTC.CEx L}
    {n : ℕ} {nums : Fin n → QPBXTC.NumD L} {cs : Fin n → QPBXTC.CEx L}
    (he : QPBXTC.CLEx.lforgetC A = .shell ν a κ s n nums cs) :
    ∃ y, QUY1Tree.sub T₀ (steps fs) = some y ∧ Host F γ ω L j y (QPBXTC.CLEx.lforgetC A) := by
  obtain ⟨y,hy,_,hl⟩ := d.aligned hq hv
  refine ⟨y,hy,?_⟩
  have dead : ∀ {R : Seed.Rel L}, Seed.TF R y (QPBXTC.CLEx.lforgetC A) → False := by
    intro R ht
    rw [he] at ht
    cases ht
    exact leaf_dead hl
  induction fs using List.reverseRecOn with
  | nil =>
    have hroot := Seed.root d.legal d.fail d.nopre d.inside (m := 0) (Nat.zero_le _)
    rw [← forget _ _ _ hv] at hroot
    obtain rfl : T₀ = y := Option.some.inj hy
    exact False.elim (dead hroot)
  | append_singleton l f _ =>
    rw [steps_append,List.append_assoc] at hq
    rw [plug_append] at hv
    obtain ⟨x,hx,ha,hxl⟩ := d.aligned hq hv
    obtain ⟨z,hz,hh⟩ := Aligned.last (f := f) (τ := A) ha hxl
    have eq : steps (l ++ [f]) = steps l ++ offset f := by
      rw [steps_append, steps_cons]
      exact congrArg (steps l ++ ·) (List.append_nil _)
    rw [eq, QUY1Tree.sub_append, hx, Option.bind_some, hz] at hy
    obtain rfl := Option.some.inj hy
    exact hh.resolve_left dead

end QATail
