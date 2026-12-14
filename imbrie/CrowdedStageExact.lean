import imbrie.CrowdedStage

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.CrowdedRun.Stage
open RecordStage RecordStage.Words
open GraphRotation.ConnectorGraded.Exact (defectSum)
open BoundedMBL.Interaction (ad ad_apply)
variable {d : Setup} {L : ℕ}

private theorem partition (w : Disorder) (xs : List (Word d.o L)) (f : Word d.o L → Bool) :
    total w xs = total w (xs.filter f) + total w (xs.filter fun x => !f x) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,↓reduceIte,
      Bool.false_eq_true,List.map_cons,List.sum_cons,total] at *
    all_goals (rw [ih]; abel)

theorem split_sum (s : State d L) (β : ℝ) (k a b : ℕ) (w : Disorder) :
    total w s.regular = total w (os s β k a b) + total w (ordinary s β k a b) := by
  rw [partition w s.regular (selected a b)]
  have halves (xs : List (Word d.o L)) : total w xs =
      total w (xs.map (off s β k a)) + total w (xs.map (diag s β k a)) := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      let D := diagonal (x.data.expr w).diag
      change x.data.expr w + total w xs = ((x.data.expr w-D) + total w _) + (D + total w _)
      rw [ih]; abel
  change total w (chosen s a b) + total w (carry s a b) = _
  rw [halves (chosen s a b),ordinary,Series.append]
  unfold os ds; abel

theorem fresh_sum (s : State d L) (β : ℝ) (k a b : ℕ) (u w : Disorder) (hc : allCrowded s β k a b) :
    let G := gs s β k a b
    ((fresh s β k a b u).map fun x => defectSum (total w G) (x.expr w)).sum =
      defectSum (total w G) (ad (total w G) (s.ref w) + total w (os s β k a b)) := by
  let A := total w (gs s β k a b)
  have h (xs : List (Word d.o L)) (serial : ℕ)
      (all : ∀ x ∈ xs, (principal s β k a x).crowded = true) :
      ((xs.zipIdx serial).map fun z => defectSum A (((principal s β k a z.1).origin u z.2).expr w)).sum =
      defectSum A (ad (total w (xs.flatMap (gen s β k a))) (s.ref w) + total w (xs.map (off s β k a))) := by
    induction xs generalizing serial with
    | nil => simp [total,ad_apply,GraphRotation.ConnectorGraded.Exact.defectSum_zero]
    | cons x xs ih =>
      simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,List.flatMap_cons,Series.append]
      rw [ih _ (fun y hy => all y (List.mem_cons_of_mem _ hy)),← Prefix.integral_add,
        gen_eq _ _ _ _ _ (all x List.mem_cons_self)]
      congr 1
      let O := (principal s β k a x).O.expr w
      let B := (principal s β k a x).A w
      let Z := total w (xs.flatMap (gen s β k a))
      let Y := total w (xs.map (off s β k a))
      change (O+ad B ((principal s β k a x).reference w)) + (ad Z (s.ref w) + Y) =
        ad (B+Z) (s.ref w) + (O+Y)
      have ref : (principal s β k a x).reference w = s.ref w := by simp [principal,Principal.reference,State.ref,total,List.map_map,Function.comp_def]
      rw [ref]
      simp only [ad_apply,add_mul,mul_add]; abel
  simpa only [A,fresh,gs,os,List.map_map,Function.comp_def] using h (chosen s a b) 0 hc

theorem weak_exact (s : State d L) (β : ℝ) (k a b N : ℕ) (u w : Disorder)
    (hc : allCrowded s β k a b) (hs : s.Exact u w) : (weak s β k a b u N).Exact u w := by
  let G := gs s β k a b
  let P := os s β k a b
  let T := ordinary s β k a b
  let t : Birth.Records.Clock := ⟨k,.bch,0⟩
  let A := total w G
  let E := s.ref w
  let X := (s.U w : Op L)*boxHam d.γ w d.o L*star (s.U w : Op L)
  let f := Series.correction G P T t
  have init : X = E + total w P + total w T + s.tail.value u w + s.pending.value w := by
    change X = E + total w s.regular + _ + _ at hs
    rw [hs,split_sum s β k a b w]; dsimp only [P,T]; abel
  have conv := Series.converges w G P T t E
  have series := (conv.summable.sum_add_tsum_nat_add N).trans conv.tsum_eq
  have rot := BlockStage.transported_step A E (total w P) (total w T) _ _ X _ init series
  have unit : star (rotation s β k a b w : Op L) = exp (-A) := by
    change star (exp A) = _; rw [star_exp,skew]
  have lhs : (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L) * boxHam d.γ w d.o L *
      star (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L) = BlockStage.act A X := by
    change (_ * (s.U w : Op L)) * _ * star ((rotation s β k a b w : Op L) * (s.U w : Op L)) = _
    rw [star_mul,unit]; simp only [BlockStage.act,X,mul_assoc]; rfl
  change _ = (bareDiagonal w d.o L + total w (s.bank ++ atoms s β k a b)) +
    total w (carry s a b ++ (List.range N).flatMap f) +
    (BlockStage.act A (s.tail.value u w) + ∑' m, total w (f (m+N))) +
    (BlockStage.act A (s.pending.value w) + _)
  change (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L)*boxHam d.γ w d.o L*star (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L) = _
  rw [lhs,rot,Series.append,atoms_sum,Series.append,Tail.sum_layers,fresh_sum s β k a b u w hc]
  change _ = _ + _ + _ + (BlockStage.act A (s.pending.value w) + defectSum A (ad A E + total w P))
  simp only [T,ordinary,Series.append,E,State.ref,f,A,G,P,t]
  abel

end ImbrieModel.CrowdedRun.Stage
