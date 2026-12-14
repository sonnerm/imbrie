import imbrie.QATailHostCross

/-! # Lifting a crossing through the principal and connector slots -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
  {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
  {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
local notation "K₀" => strip (QPT2Cover.St F γ ω L j) a b
variable {c : ℝ} {n : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin n → Finset (Fin L)} {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
    {r : Fin n} {after : List (QFClsTrS.Frame L)}
local notation "Z₀" => QRM7.zcells F γ L ω j i
local notation "M₀" => QRL6V2C.nodeCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
local notation "E₀" => QPBXTCLink.rootE F γ L ω j i
variable {ν : QPBXT.SInfo L} {κ : Config L → Config L → ℝ} {nums : Fin n → QPBXTC.NumD L}
local notation "A₀" => QPBXTC.CLEx.shell ν c κ S z w s n nums T u v as

theorem Boundary.port_away (d : Boundary F γ ω L j i t τ σ q a b)
    (h : p ++ [0] <+: q ++ [0]) (k : ℕ) : a ∉ Z₀ (port p k) := by
  have hx := QRM7.QCurrentTail.zcells_prefix h d.key
  intro hy
  apply d.wall.inner
  exact QRM7.QCurrentTail.incomparable_cells_repeated (by simp [port,List.prefix_append_right_inj])
    (by simp [port,List.prefix_append_right_inj]) hx hy

theorem Boundary.start (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = steps fs) (hv : QFClsTrS.plugAll fs A₀ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hz : QPBXTC.CLEx.lEvalC A₀ ≠ 0) (hd : QFClsPin.BlkD K₀ (QPBXTC.CLEx.lEvalC A₀)) :
    Pass Y₀ a b (M₀ (steps fs)) (QPBXTC.CLEx.lEvalC A₀) := by
  refine d.host_cross (p := []) (by simpa using hq) hv hz (fun _ => hd) ?_ ?_
  · intro _ hb
    rw [← hq] at hb
    exact False.elim (d.other hb)
  · intro k ha
    exact False.elim (d.port_away (p := steps fs) (by rw [hq]) k.val ha)

theorem Boundary.sprin (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = steps fs ++ 0 :: p) (hv : QFClsTrS.plugAll fs A₀ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hz : QPBXTC.CLEx.lEvalC A₀ ≠ 0)
    (ih : Pass Y₀ a b (Z₀ (steps fs ++ [0])) (QPBXTC.CLEx.lEvalC s)) :
    Pass Y₀ a b (M₀ (steps fs)) (QPBXTC.CLEx.lEvalC A₀) := by
  refine d.host_cross hq hv hz ?_ ih.after ?_
  · intro hb
    exact QFClsTrP.blkD_shellHom _ _ (QFClsTrP.blkD_cmp_of (ih.before (fun h => hb (principal_subset _ _ _ h))))
  · intro k ha
    have hp : steps fs ++ [0] <+: q ++ [0] := ⟨p ++ [0],by simp [hq]⟩
    exact False.elim (d.port_away hp k.val ha)

theorem port_prefix {k l : ℕ} (h : port p k <+: port p l) : k = l := by
  simp only [port,List.prefix_append_right_inj,List.cons_prefix_cons] at h
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => rfl
    | succ l => simp [List.replicate_succ] at h
  | succ k ih =>
    cases l with
    | zero => simp [List.replicate_succ] at h
    | succ l =>
      apply congrArg Nat.succ
      apply ih
      simpa only [List.replicate_succ,List.cons_append,List.cons_prefix_cons,true_and] using h

local notation "A₁" => QPBXTC.CLEx.shell ν c κ S z w s n nums T u v (Function.update as r (QFClsTrS.plugAll after N))

theorem Boundary.sconn (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = port (steps fs) r.val ++ steps after)
    (hv : QFClsTrS.plugAll fs A₁ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hz : QPBXTC.CLEx.lEvalC A₁ ≠ 0) (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock)
    (ih : Pass Y₀ a b (Z₀ (port (steps fs) r.val)) (QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll after N))) :
    Pass Y₀ a b (M₀ (steps fs)) (QPBXTC.CLEx.lEvalC A₁) := by
  have hq' : q = steps fs ++ 1 :: (List.replicate r.val 1 ++ [0] ++ steps after) := by
    simp only [hq,port,List.append_assoc,List.cons_append]
  obtain ⟨_,hy,ha⟩ := d.toTrail.host hq' hv (by rw [QPBXTC.CLEx.lforgetC])
  have hp := ha.principal d.legal d.fail.1 hy
  rw [QPBXTC.CLEx.lforgetC,Principal] at hp
  have hs := hp cut _ (subs (Valid.path (valid hv))).1
  have h1 : ¬ q <+: steps fs ++ [0] := by simp [hq',List.prefix_append_right_inj]
  have h2 : ¬ (steps fs ++ [0]) <+: q := by simp [hq',List.prefix_append_right_inj]
  have key := QRM7.QCurrentTail.zcells_prefix (List.prefix_append q [0]) d.key
  obtain ⟨coef,floor⟩ := ha.cost d.legal d.fail.1 hy
  have sig : Signal Y₀ a b (Z₀ (steps fs ++ [0])) (QPBXTC.CLEx.lEvalC s) := by
    refine d.sibling coef (fun hx => d.wall.inner (QRM7.QCurrentTail.incomparable_cells_repeated h1 h2 key hx)) hs ?_
    intro small
    have ht := ha.timed
    rw [QPBXTC.CLEx.lforgetC,Timed] at ht
    have hk := ht.2.2 r
    simp only [Function.update_self] at hk
    have le := (along hk).1
    rw [hc] at le
    have lb := d.gen _ (Nat.lt_succ_of_le le)
    exact False.elim ((not_lt_of_ge (lb.trans (by exact_mod_cast floor))) small)
  refine d.host_cross hq' hv hz ?_ sig.after ?_
  · intro hb
    exact QFClsTrP.blkD_shellHom _ _ (QFClsTrP.blkD_cmp_of (sig.before (fun h => hb (principal_subset _ _ _ h))))
  · intro k hk hb
    by_cases e : k = r
    · subst k
      rw [Function.update_self]
      exact ih.after hk hb
    · have hpre : port (steps fs) r.val <+: q := ⟨steps after,hq.symm⟩
      have hr := QRM7.QCurrentTail.zcells_prefix hpre key
      exact False.elim (d.wall.inner (QRM7.QCurrentTail.incomparable_cells_repeated
        (fun h => e (Fin.ext (port_prefix h))) (fun h => e (Fin.ext (port_prefix h).symm)) hk hr))

end QATail
