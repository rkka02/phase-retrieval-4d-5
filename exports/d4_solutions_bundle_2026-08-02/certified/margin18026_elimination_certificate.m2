-- 자동 생성 (2026-08-02): frames/frame_d4_m11_margin18026.json 에 대한
-- Vinzant 원증명 route 인증서. 생성기: verifier/certify_d4_candidate.py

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
    {48,2-44*jj,10+24*jj,1-9*jj},
    {48,-20+13*jj,8+17*jj,5-28*jj},
    {-21+5*jj,-2-34*jj,7+9*jj,48},
    {48,-3-24*jj,10+10*jj,-23+13*jj},
    {-15,48,-5-24*jj,11+10*jj},
    {4+47*jj,-23-jj,10+16*jj,48},
    {2-24*jj,8+21*jj,2-14*jj,48},
    {-13+43*jj,34-24*jj,48,6-38*jj},
    {-17+27*jj,48,-26-29*jj,25-3*jj},
    {21-13*jj,1-21*jj,9-22*jj,48},
    {-3-6*jj,2-10*jj,7-12*jj,48}
    };

LinR = V/(v -> (
    matrix{{con(v#0),con(v#1),con(v#2),con(v#3)}}
    * Q * transpose(matrix{v})
    )_(0,0));
use S;
L = ideal(sub(matrix{LinR},S));
pts = rk2 + L;

print "PHASEVERIFY_BEGIN";
print "SYSTEM=EVOLVED_D4_M11_MARGIN18026_GRID48_ELIMINATION_ROUTE";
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
   affineDegree == eliminantDegree and rc == 0 and #patchFailures == 0 then
    print "STATUS=PASS_CANDIDATE_CERTIFICATE"
else
    print "STATUS=FAIL_OR_INCONCLUSIVE";
print "PHASEVERIFY_END";
