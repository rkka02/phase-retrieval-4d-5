-- Exact modern replay of Cynthia Vinzant's d=4, m=11 certificate.
-- Paper: arXiv:1502.04656.  This is the original construction rewritten to
-- use the current RealRoots package rather than the obsolete realroots2 package.
-- 2026-08-02: renamed the formal imaginary unit ii -> jj; in Macaulay2 1.26 `ii`
-- is the built-in numeric imaginary unit and cannot be a polynomial variable.

needsPackage "RealRoots";

-- Real Hermitian coordinates.  The variable order matches Vinzant's code.
S = QQ[
    X_(1,1),X_(1,2),X_(1,3),X_(1,4),
    X_(2,2),X_(2,3),X_(2,4),X_(3,3),X_(4,4),
    Y_(1,2),Y_(1,3),Y_(1,4),Y_(2,3),Y_(2,4),X_(3,4),Y_(3,4)
    ];

-- Build Q over QQ(i), then descend the determinantal ideal back to QQ.
kk = frac(QQ[jj]/ideal(jj^2+1));
R = kk[
    X_(1,1),X_(1,2),X_(1,3),X_(1,4),
    X_(2,2),X_(2,3),X_(2,4),X_(3,3),X_(4,4),
    Y_(1,2),Y_(1,3),Y_(1,4),Y_(2,3),Y_(2,4),X_(3,4),Y_(3,4)
    ];
con = map(R,R,{jj => -jj});

Q = matrix(R, {
    {X_(1,1), X_(1,2)+jj*Y_(1,2), X_(1,3)+jj*Y_(1,3), X_(1,4)+jj*Y_(1,4)},
    {X_(1,2)-jj*Y_(1,2), X_(2,2), X_(2,3)+jj*Y_(2,3), X_(2,4)+jj*Y_(2,4)},
    {X_(1,3)-jj*Y_(1,3), X_(2,3)-jj*Y_(2,3), X_(3,3), X_(3,4)+jj*Y_(3,4)},
    {X_(1,4)-jj*Y_(1,4), X_(2,4)-jj*Y_(2,4), X_(3,4)-jj*Y_(3,4), X_(4,4)}
    });

rk2R = minors(3,Q);
rk2 = ideal(sub(mingens rk2R,S));
if not (rk2R == sub(rk2,R)) then error "rank<=2 ideal did not descend to QQ";

V = {
    {1,0,0,0},
    {0,1,0,0},
    {0,0,1,0},
    {0,0,0,1},
    {1,9*jj,-5-7*jj,-6-7*jj},
    {1,1-jj,-5-2*jj,-1-8*jj},
    {1,-2+4*jj,-4-2*jj,3+8*jj},
    {1,-3+jj,1-8*jj,7-6*jj},
    {1,3-3*jj,-8+7*jj,-6-2*jj},
    {1,-3+5*jj,5+6*jj,2*jj},
    {1,-3+8*jj,5-5*jj,-6-4*jj}
    };

LinR = V/(v -> (
    matrix{{con(v#0),con(v#1),con(v#2),con(v#3)}}
    * Q * transpose(matrix{v})
    )_(0,0));
use S;
L = ideal(sub(matrix{LinR},S));
pts = rk2 + L;

print "PHASEVERIFY_BEGIN";
print "SYSTEM=VINZANT_D4_M11_ORIGINAL_ELIMINATION_ROUTE";
dimPts = dim pts;
degPts = degree pts;
print ("CONE_DIMENSION=" | toString dimPts);
print ("CONE_DEGREE=" | toString degPts);

projPts = eliminate({
    X_(1,1),X_(1,2),X_(1,3),X_(1,4),X_(2,2),X_(2,3),X_(2,4),
    X_(3,3),X_(4,4),Y_(1,2),Y_(1,3),Y_(1,4),Y_(2,3),Y_(2,4)
    }, pts);
f = (mingens projPts)_(0,0);
eliminantDegree = first degree f;
print ("ELIMINANT_DEGREE=" | toString eliminantDegree);
load "macaulay2/vinzant_published_eliminant.m2";
publishedEliminantMatch = ideal(f) == ideal(fPublished);
print ("PUBLISHED_ELIMINANT_MATCH_UP_TO_NONZERO_RATIONAL_SCALE=" | toString publishedEliminantMatch);

T = QQ[u];
mm = map(T,S,{0,0,0,0,0,0,0,0,0,0,0,0,0,0,u,1});
F = mm(f);
affineDegree = first degree F;
rc = realCount F;
print ("AFFINE_PATCH_DEGREE=" | toString affineDegree);
print ("AFFINE_PATCH_REAL_ROOT_COUNT=" | toString rc);

-- Cover y34=0 by setting each homogeneous coordinate in turn equal to one.
xyvar = flatten entries vars S;
patchFailures = select(
    xyvar,
    Z -> not ((pts + ideal(Y_(3,4), Z-1)) == ideal(1_S))
    );
print ("Y34_ZERO_PATCH_FAILURE_COUNT=" | toString(#patchFailures));  -- toString #x 는 인덱싱으로 파싱됨 (2026-08-02)
print ("Y34_ZERO_PATCH_FAILURE_VARIABLES=" | toString patchFailures);

if dimPts == 1 and degPts == 20 and eliminantDegree == 20 and
   publishedEliminantMatch and affineDegree == 20 and rc == 0 and #patchFailures == 0 then
    print "STATUS=PASS_VINZANT_CERTIFICATE_REPRODUCED"
else
    print "STATUS=FAIL_OR_INCONCLUSIVE";
print "PHASEVERIFY_END";
