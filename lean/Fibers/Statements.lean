-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fibers.Closed

@[expose] public section
namespace Fibers

/-- Theorem 1.1(a). In dimension d+1 with d positive take an origin-symmetric
convex body with first projection [−L,L]. If almost every interior section
is a parallelepiped with center c+xv, the isotropic constant is at most
1/√12 with equality exactly for a centered parallelepiped. -/
theorem slicing_boxes : SlicingBox := slicing_box

/-- Theorem 1.1(b). In dimension d+1 with d positive take an origin-symmetric
convex body with first projection [−L,L]. If every interior section is
an ellipsoid with center c+xv, the body’s isotropic constant is at most that
of the cylinder over the d-ball. Equality characterizes linear images
of this cylinder. For d at least two the upper bound is below 1/√12. -/
theorem slicing_ellipsoids : SlicingEllipsoid := slicing_ellipsoid

/-- Theorem 2.1. On a nonempty finite or infinite half-interval take a
positive density h, potential V and positive definite matrix M of positive
order, all locally absolutely continuous. Assume integrability of h times
1 + abs(V) + trace M, the matrix comparison, both nonnegative deficits
and the almost everywhere slope bound in Conditions. The axial second
moment is finite and the determinant bound holds. Equality requires
and is implied by a finite endpoint, constant V, zero pointwise deficit
and either a constant matrix or a single taper after a fixed congruence. -/
theorem profile_comparison : Profile.ProfileClaim := Profile.profile

/-- Theorem 4.1. On a nonempty finite or infinite half-interval take a convex
nondecreasing potential V with V(0) = 0 and positive concave nonincreasing
scales equal to one at zero. Assume finite axial mass. Take a nonempty
finite list of independent centered factor densities in positive dimensions,
with finite entropy and finite positive definite covariance. The joint gap
dominates the sum of the block gaps, in any slot ordering. Equality holds
exactly for a finite endpoint, constant V and constant scales except for
at most one scalar block tapering linearly to zero at the endpoint.
For scalar factors uniform on [−1,1], zero gap gives a uniform product of
intervals, possibly with one axial pair forming a diamond. -/
theorem scaled_factors : BlocksClaim ∧ IntervalClaim := ⟨scaled_blocks, intervals⟩

/-- Corollary 4.3. Take an origin-symmetric convex body in dimension n+1 with n positive,
axis projection [−b,b] for b positive and convex nondecreasing potential on [0,b).
Suppose almost every interior section is an affine cube with center c+xv.
The weighted gap is nonnegative and vanishes precisely for a parallelepiped
with constant potential on the half-open interval. -/
theorem box_sections : ParallelClaim := parallel_sections

/-- Proposition 4.4. Take an origin-symmetric convex body in dimension n+1 with n positive,
axis projection [−b,b] for b positive and convex nondecreasing potential on [0,b).
If every interior section is an ellipsoid with center c+xv, the weighted gap of the body
is at least the n-ball gap, positive for n at least two. Equality requires
constant potential and the stated cylinder or one-dimensional diamond form
after a shear, and these cases suffice. -/
theorem ellipsoid_sections : EllipsoidClaim := Ellipsoid.prop44

/-- Theorem 5.1. In positive fiber dimension on a nonempty finite or infinite
half-interval, assume normalized positive concave nonincreasing half-widths,
a convex nondecreasing potential V with V(0) = 0, finite axial mass and
odd centers with the two concavity conditions in Compatible. Total
variation distance to the family of centered parallelepiped laws is at
most C times the gap with centers set to zero. For an absolute positive
threshold θ, if θ times each half-width plus or minus the corresponding center
is concave on the positive half, the moving gap is at least half the
centered gap and controls the distance with factor 2C. Zero moving gap
then characterizes linear centers and the finite constant-potential
profiles in Shape. -/
theorem moving_centers : StabilityClaim := box_stability

/-- Theorem 6.1. In positive fiber dimension take a nonnegative bend t,
unit half-widths up to t, then affine half-widths with rates of decrease in [0,1]
over one more unit of the positive axis. Use their even extensions and
odd centers on the full interval. Assume the resulting set is an
origin-symmetric convex body. Its uniform gap is nonnegative with
equality precisely for centered parallelepipeds. -/
theorem common_break : BendClaim := common_bend

/-- Theorem 7.1. For a nonempty finite list of origin-symmetric convex bodies in direct
sum coordinates with one common axis, in any ordering of the slots, the gap
of the sum dominates the sum of the enlarged gaps. If every enlargement
satisfies the sharp bound with rigidity, the sum does too. For any body the
mean chord length is invariant under a change of linear complement and
transverse basis that preserves the axial unit. -/
theorem common_line : LineClaim ∧ ComplementClaim := ⟨Sums.lineClaim, Sums.complement⟩

/-- Theorem 7.2. Take a finite tree of origin-symmetric planar convex bodies
and nonzero attachment vectors at both
ends of each edge. For any surjective quotient map whose kernel is generated
by the edge differences, the dimension equals the vertex count plus one
and the sum satisfies the sharp bound with rigidity. -/
theorem planar_tree : TreeClaim := tree_sums

end Fibers
