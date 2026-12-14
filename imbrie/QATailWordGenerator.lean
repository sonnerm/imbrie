import imbrie.QATailFoldRun

/-! # The crossing rule when the path enters the word at a generator -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
  {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
variable {c : ℝ} {n : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin n → Finset (Fin L)} {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
    {r : Fin n} {after : List (QFClsTrS.Frame L)}
local notation "Z₀" => QRM7.zcells F γ L ω j i
local notation "M₀" => QRL6V2C.nodeCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
local notation "E₀" => QPBXTCLink.rootE F γ L ω j i

local notation "W₁" => QPBXTC.CLEx.word c S z w s n T u v (Function.update as r (QFClsTrS.plugAll after N))

theorem Boundary.seed_signal (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = steps fs ++ 1 :: p)
    (hv : QFClsTrS.plugAll fs W₁ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) :
    Signal Y₀ a b (Z₀ (steps fs ++ [0])) (QPBXTC.CLEx.lEvalC s) := by
  have hm : (F.Pr γ ω).a (σ.clock+1) ≤ (F.Pr γ ω).a (σ.clock+2) :=
    (SH.withRq_valid F.bp d.legal.valid).a_mono.monotone (Nat.le_succ _)
  have ht := Seed.root d.legal d.fail d.nopre d.band_sites hm
  rw [← forget _ _ _ hv] at ht
  obtain ⟨_,_,_,pr,_,_,hsub,_⟩ := QAOrigin.origin F γ ω L d.occ d.exposed
  have hl : QUY1Tree.sub T₀ (steps fs ++ (1 :: p) ++ [0]) = some pr := by
    rw [← hq]
    exact QRL6V2CLink.sub_snoc hsub rfl
  have hu := valid hv
  have supp := path_sites d.legal d.fail.1 ht hl hu
  obtain ⟨coef,hb⟩ := path_seed d.legal d.fail.1 le_rfl ht hl hu hc
  have h1 : ¬ q <+: steps fs ++ [0] := by simp [hq, List.prefix_append_right_inj]
  have h2 : ¬ (steps fs ++ [0]) <+: q := by simp [hq, List.prefix_append_right_inj]
  have hkey := QRM7.QCurrentTail.zcells_prefix (List.prefix_append q [0]) d.key
  refine d.sibling coef (fun hx => d.wall.inner (QRM7.QCurrentTail.incomparable_cells_repeated h1 h2 hkey hx)) supp ?_
  intro h
  apply hb
  exact_mod_cast h.trans_le d.seed

theorem Boundary.wgen (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = slot (steps fs) r.val ++ steps after)
    (hv : QFClsTrS.plugAll fs W₁ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hz : QPBXTC.CLEx.lEvalC W₁ ≠ 0) (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock)
    (ih : Pass Y₀ a b (M₀ (slot (steps fs) r.val)) (QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll after N))) :
    Pass Y₀ a b (Z₀ (steps fs)) (QPBXTC.CLEx.lEvalC W₁) := by
  have hq' : q = steps fs ++ 1 :: (List.replicate r.val 2 ++ steps after) := by
    simp only [hq,slot,List.append_assoc,List.cons_append]
  obtain ⟨y,hy,he,hl⟩ := d.toTrail.aligned hq' hv
  rw [QPBXTC.CLEx.lforgetC] at he
  obtain ⟨clk,sk,iv,x,ys,gs,rfl,_,hg,hw⟩ := in_word_full he hl
  have eq : QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll after N) =
      QPBXTC.CLEx.lforgetC (Function.update as r (QFClsTrS.plugAll after N) r) := by
    rw [Function.update_self]
  have hn := hw.in_generator (r := r) eq
  rw [hc] at hn
  have hstart := hw.starts (r := r) eq
  have hchild := Valid.path (valid hv)
  refine d.fold hy hg (hw.plain d.legal d.fail.1) hchild hz (d.seed_signal hq' hv hc) ?_
  intro k
  have hi := hw.info d.legal d.fail.1 hy k
  have hmem : Valid (QPBXTC.stdPlanC cut) (Function.update as r (QFClsTrS.plugAll after N) k) := (subs hchild).2 k
  by_cases hk : k = r
  · subst k
    have hs := hi.sites cut _ hmem
    rw [Function.update_self] at hs ⊢
    exact ih.signal hi.interval hs
  · refine d.generator hi ?_ (d.gen clk hn) hmem
    rw [hq]
    exact slots_disjoint (fun e => hk (Fin.ext e.symm)) hstart

end QATail
