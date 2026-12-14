import imbrie.QAPairList
import imbrie.QAPairOperate
import imbrie.QAPairPrim

/-! # Hard visits supply the lower cutoff when a generator moves -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

theorem ls_children {c : ℝ} {g : Disorder → Prefix.Generator L} {g' : I1ZRoster.RT L} (hg : Reg J 1 g g')
    {xs : Disorder → List (Prefix.Regular L)} {ys : List (I1ZRoster.RT L)} (h : LS J c xs ys) :
    LS J c (fun x => Prefix.children (g x) (xs x)) (I1ZRoster.rChildren g' ys) := by
  unfold Prefix.children I1ZRoster.rChildren
  refine ls_flatMap h (B := fun x a => if Prefix.Joins (g x).visit a.visit then
    [Prefix.bracket (g x) a] else []) ?_
  intro f y hf
  have hj : ∀ x, Prefix.Joins (g x).visit (f x).visit ↔ I1ZRoster.rJoins g'.visit y.visit = true := by
    intro x
    rw [(I1ZSkel.sk_eq_iff.mp (hg.1 x)).2.1, (I1ZSkel.sk_eq_iff.mp (hf.1 x)).2.1]; simp [I1ZRoster.rJoins, Prefix.Joins]
  by_cases hJ : I1ZRoster.rJoins g'.visit y.visit = true
  · simp only [hJ, ite_true]
    refine (ls_single (bracket hg hf)).congr fun x => ?_
    simp [(hj x).mpr hJ]
  · simp only [hJ]
    exact LS.nil fun x => by simp [hj x, hJ]

theorem ls_layer {c : ℝ} {gs : Disorder → List (Prefix.Generator L)} {gs' : List (I1ZRoster.RT L)}
    (hg : LS J 1 gs gs') {xs : Disorder → List (Prefix.Regular L)} {ys : List (I1ZRoster.RT L)} (h : LS J c xs ys)
    (p : ℕ) : LS J c (fun x => Prefix.layer (gs x) (xs x) p) (I1ZRoster.rLayer gs' ys p) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    refine ls_flatMap hg (B := fun x g => Prefix.children g (Prefix.layer (gs x) (xs x) p)) ?_
    intro f y hf
    exact ls_children hf ih

theorem ls_scale {c : ℝ} {xs : Disorder → List (Prefix.Regular L)} {ys : List (I1ZRoster.RT L)} (h : LS J c xs ys)
    (a : ℝ) (q : ℚ) (ha : a = (q : ℝ)) (hq : 0 ≤ q) : LS J c (fun x => (xs x).map (Prefix.scale a)) (ys.map (I1ZRoster.rScale q)) :=
  ls_map h (M := fun _ => Prefix.scale a) (fun _ _ hf => scale hf a q ha hq)

theorem ls_correction {c : ℝ} {gs : Disorder → List (Prefix.Generator L)} {gs' : List (I1ZRoster.RT L)}
    (hg : LS J 1 gs gs') {off ord : Disorder → List (Prefix.Regular L)} {off' ord' : List (I1ZRoster.RT L)}
    (ho : LS J c off off') (hr : LS J c ord ord') (k : ℕ) :
    LS J c (fun x => Prefix.correction (gs x) (off x) (ord x) k) (I1ZRoster.rCorrection gs' off' ord' k) :=
  ls_append (ls_scale (ls_layer hg ho _) _ _ (by push_cast; rfl) (by positivity)) (ls_scale (ls_layer hg hr _) _ _ (by push_cast; rfl) (by positivity))

theorem ls_leaves (J : Move D) (L : ℕ) :
    LS J 1 (fun x => Prefix.leaves D.γ x D.o L) (I1ZRoster.rLeaves L) := by
  unfold Prefix.leaves I1ZRoster.rLeaves
  have key : ∀ (m : ℕ) (f : Fin m → Fin L),
      LS J 1 (fun x => List.ofFn fun i => Prefix.leaf D.γ x D.o (f i))
        (List.ofFn fun i => I1ZRoster.rLeaf (f i)) := by
    intro m
    induction m with
    | zero => intro f; exact LS.nil fun _ => rfl
    | succ m ih =>
      intro f
      simp only [List.ofFn_succ]
      exact LS.cons (fun x => Prefix.leaf D.γ x D.o (f 0))
        (fun x => List.ofFn fun i => Prefix.leaf D.γ x D.o (f i.succ)) (fun _ => rfl)
        (leaf J (f 0)) (ih _)
  exact key L id

structure Run (J : Move D) {N : ℕ} (s : Disorder → Prefix.State L N) (r : I1ZRoster.RState L) : Prop where
  diag : LS J 1 (fun x => (s x).diagonal) r.diagonal
  reg : LS J 1 (fun x => (s x).regular) r.regular

theorem sel_pq' (j : ℕ) (a : Prefix.Regular L) (y : I1ZRoster.RT L) (h : I1ZSkel.skOf a = y.sk) :
    Prefix.select j a = I1ZRoster.rSelect j y := by
  simp [Prefix.select, I1ZRoster.rSelect, (I1ZSkel.sk_eq_iff.mp h).1]

theorem adv (N j : ℕ) {s : Disorder → Prefix.State L N} {r : I1ZRoster.RState L} (hr : Run J s r) (hh : QULa.SH J.mask D.o r) :
    LS J 1 (fun x => Prefix.generators D.χ D.n x D.o j (s x)) (I1YRoster.yGens j r) ∧
    LS J 1 (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (I1ZRoster.rSelect j)).map I1YRoster.yOff) ∧
    LS J 1 (fun x => ((s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart) ++ (s x).regular.filter fun a => !Prefix.select j a)
      ((r.diagonal ++ (r.regular.filter (I1ZRoster.rSelect j)).map I1YRoster.yDiag) ++
        r.regular.filter fun a => !I1ZRoster.rSelect j a) := by
  have hc : LS J 1 (fun x => ((s x).regular.filter (Prefix.select j)))
      (r.regular.filter (I1ZRoster.rSelect j)) := ls_filter hr.reg (sel_pq' j)
  have hn : LS J 1 (fun x => ((s x).regular.filter fun a => !Prefix.select j a))
      (r.regular.filter fun a => !I1ZRoster.rSelect j a) :=
    ls_filter hr.reg (fun a y ha => by rw [sel_pq' j a y ha])
  have hds : LS J 1 (fun x => (s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart)
      (r.diagonal ++ (r.regular.filter (I1ZRoster.rSelect j)).map I1YRoster.yDiag) :=
    ls_append hr.diag (ls_map hc (M := fun _ => Prefix.diagonalPart) fun f y hf => diag hf)
  have hoff : LS J 1 (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (I1ZRoster.rSelect j)).map I1YRoster.yOff) :=
    ls_map hc (M := fun _ => Prefix.offPart) fun f y hf => off hf
  refine ⟨?_, hoff, ls_append hds hn⟩
  have := ls_map_mem hc (M := fun x a => Prefix.invert D.χ D.n x D.o (Prefix.offPart a))
    (g := I1YRoster.yOff) fun f y hy hf => invert (off hf) (hh.2.1 y (List.mem_filter.mp hy).1)
  refine this.congr fun x => ?_
  simp [Prefix.generators, List.map_map, Function.comp_def]

theorem advance (N j : ℕ) {s : Disorder → Prefix.State L N} {r : I1ZRoster.RState L} (hr : Run J s r) (hh : QULa.SH J.mask D.o r) :
    Run J (fun x => Prefix.advance D.χ D.n x D.o j (s x)) (I1YRoster.yAdvance N j r) := by
  have hc : LS J 1 (fun x => ((s x).regular.filter (Prefix.select j)))
      (r.regular.filter (I1ZRoster.rSelect j)) := ls_filter hr.reg (sel_pq' j)
  have hn : LS J 1 (fun x => ((s x).regular.filter fun a => !Prefix.select j a))
      (r.regular.filter fun a => !I1ZRoster.rSelect j a) :=
    ls_filter hr.reg (fun a y ha => by rw [sel_pq' j a y ha])
  have hds : LS J 1 (fun x => (s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart)
      (r.diagonal ++ (r.regular.filter (I1ZRoster.rSelect j)).map I1YRoster.yDiag) :=
    ls_append hr.diag (ls_map hc (M := fun _ => Prefix.diagonalPart) fun f y hf => diag hf)
  have hoff : LS J 1 (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (I1ZRoster.rSelect j)).map I1YRoster.yOff) :=
    ls_map hc (M := fun _ => Prefix.offPart) fun f y hf => off hf
  have hgs : LS J 1 (fun x => Prefix.generators D.χ D.n x D.o j (s x)) (I1YRoster.yGens j r) := by
    have := ls_map_mem hc (M := fun x a => Prefix.invert D.χ D.n x D.o (Prefix.offPart a))
      (g := I1YRoster.yOff) fun f y hy hf => invert (off hf) (hh.2.1 y (List.mem_filter.mp hy).1)
    refine (this.congr fun x => ?_)
    simp [Prefix.generators, List.map_map, Function.comp_def]
  have hord := ls_append hds hn
  have hcor := fun k => ls_correction hgs hoff hord k
  exact ⟨hds, ls_append hn (ls_range N hcor)⟩

theorem run (J : Move D) (N : ℕ) :
    ∀ k, Run J (fun x => Prefix.run D.χ D.n N J.mask D.γ x D.o L k) (I1YRoster.yRun N J.mask D.o L k)
  | 0 => by
    refine ⟨LS.nil fun _ => rfl, ?_⟩
    exact ls_filter (ls_leaves J L) (fun a y ha => by simp [(I1ZSkel.sk_eq_iff.mp ha).2.1])
  | k + 1 => advance N (k + 1) (run J N k) (QULa.yRun_hard N k)

end QAPair
