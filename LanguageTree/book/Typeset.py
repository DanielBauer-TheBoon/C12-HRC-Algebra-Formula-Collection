from pathlib import Path
import re,csv,math,sys,html,os
from reportlab.pdfgen import canvas
from reportlab.lib import colors
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.lib.enums import TA_LEFT,TA_JUSTIFY
here=Path(__file__).resolve().parent
src=here
output=here
output.mkdir(exist_ok=True,parents=True)
os.chdir(here)
def file(name):
 return (src.parent/'proofs'/name) if name.endswith('.lean') else src/'Reference'/name

def rows(name):
 with file(name+'.csv').open(encoding='utf-8-sig') as f:return list(csv.DictReader(f,delimiter=';'))
for k,f in {'R':'liberation/LiberationSerif-Regular','B':'liberation/LiberationSerif-Bold','I':'liberation/LiberationSerif-Italic','BI':'liberation/LiberationSerif-BoldItalic','M':'dejavu/DejaVuSansMono','T':'liberation/LiberationSans-Regular','H':'liberation/LiberationSans-Bold','U':'dejavu/DejaVuSerif'}.items():fm.registerFont(TTFont(k,'/usr/share/fonts/truetype/'+f+'.ttf'))
fm.registerFontFamily('R',normal='R',bold='B',italic='I',boldItalic='BI')
W,H=540,752
X=54; A=W-2*X
ink='#171B20';blue='#18374A';red='#8F442B';muted='#46535B';faint='#869298'
os.environ['SOURCE_DATE_EPOCH']='1797897600'  # Edition date in UTC
c=canvas.Canvas(str(output/'The_Language_Tree.pdf'),pagesize=(W,H),pageCompression=1,invariant=1,lang='en-GB')
c.setViewerPreference('DisplayDocTitle','true')
c.setCreator('HRC-Q English edition · 1.0.0-rc.1')
c.setTitle('The Language Tree | Recovering Words, Constructions and Routes')
c.setAuthor('Daniel Bauer'); c.setSubject('HRC-Q · English edition · 1.0.0-rc.1 · 22 December 2026')
def color(q):return colors.HexColor(q)
def sw(s,f,z):return fm.stringWidth(s,f,z)
P=0;y=0;txt=[];logs=[]
def at(x,t,s,f='R',z=12,col=ink,a='l',rec=True,mw=None):
 s=str(s)
 for ch in s:
  if ord(ch) not in fm.getFont(f).face.charToGlyph:logs.append(('glyph',P,ch,f))
 w=sw(s,f,z)
 if mw and w>mw+.05:logs.append(('wide',P,s,round(w-mw,1)))
 pos=x-{'l':0,'r':w,'c':w/2}[a]
 if pos<11 or pos+w>W-11:logs.append(('off',P,s))
 if rec:txt.append(s+'\n')
 c.setFont(f,z);c.setFillColor(color(col));c.drawString(pos,H-t,s)
def line(x,t,x2,t2=None,col=faint,width=.45):
 if t2 is None:t2=t
 c.setStrokeColor(color(col));c.setLineWidth(width);c.line(x,H-t,x2,H-t2)
def ruler(t,col=blue,width=.55):line(X,t,W-X,t,col,width)
def gap(g=8):
 global y
 y+=g
def pr(s,sz=12.3,ld=None,after=10,f='R',col=ink,dx=0):
 global y
 if ld is None:ld=sz*1.345
 txt.append(re.sub(r'[~*|]','',s)+'\n\n')
 s=html.escape(s,quote=False)
 s=re.sub('~(.*?)~',lambda m:'<font name="M" size="%.2f">%s</font>'%(sz*.855,m[1]),s)
 s=re.sub(r'\*(.*?)\*',r'<b>\1</b>',s)
 s=re.sub(r'\|(.*?)\|',r'<i>\1</i>',s)
 s=re.sub('([⊕⇒∧∃∀∈⁰⟨⟩∩∅])',r'<font name="U">\1</font>',s)
 obj=Paragraph(s,ParagraphStyle('p',fontName=f,fontSize=sz,leading=ld,textColor=color(col),splitLongWords=0,spaceBefore=0,spaceAfter=0,allowWidows=1))
 w,h=obj.wrap(A-dx,1000)
 obj.drawOn(c,X+dx,H-y-h)
 y+=h+after
def sect(s):
 global y
 gap(3);at(X,y+13,s,'B',14.2,blue,mw=A);gap(23)
def cap(s):
 pr(s,10.6,13.8,12,'I',muted)
def eq(s,z=14,pre=4,post=14):
 global y
 gap(pre);at(W/2,y+z,s,'M',z,blue,'c',mw=A);gap(z+post)
def proof(s):
 global y
 if y>646:logs.append(('low proof',P,round(y)))
 y=max(642,y+3)
 ruler(y,faint,.45);gap(6)
 pr(s,10.35,13.0,0,'R',muted)
def tab(head,body,widths,fonts=None,align=None,fs=11.6,rh=21.5,after=14):
 global y
 assert abs(sum(widths)-A)<.1,(P,sum(widths))
 n=len(widths)
 fonts=fonts or ['R']*n
 align=align or 'l'*n
 ruler(y,blue,.75)
 for j,row in enumerate([head]+list(body)):
  w=X; hd=j==0
  txt.append('  |  '.join('∅, –, slash' if s=='∅    –    /' else str(s) for s in row)+'\n')
  for i,s in enumerate(row):
   f='H' if hd else fonts[i];z=min(9.25,fs) if hd else fs*(.9 if f=='M' else 1)
   wd=widths[i]
   a=align[i]
   at(w+{'l':4,'c':wd/2,'r':wd-4}[a],y+rh*.5+z*.335,str(s),f,z,blue if hd else ink,a,False,wd-7)
   w+=wd
  gap(rh)
  if hd: ruler(y,red,.47)
  elif j<len(body) and len(body)>8 and j%4==0:ruler(y,'#A9B2B7',.25)
 ruler(y,blue,.65);gap(after);txt.append('\n')
def code(s,z=9.6,ld=13.8,after=14):
 global y
 gap(3)
 for l in s.strip('\n').splitlines():at(X+8,y+z,l,'M',z,ink,mw=A-9);gap(ld)
 gap(after-3)
def finish():
 if P:
  if y>684:logs.append(('overflow',P,round(y)))
  print(P,round(y),end='  ')
  if P>1:
   ruler(700,faint,.45)
   at(X,718,'Daniel Bauer     ·     HRC-Q','I',10,muted,'l',False)
   at(W-X,718,str(P),'R',11,ink,'r',False)
   at(W/2,718,'Contents','T',8,muted,'c',False)
   c.linkRect('', 'p2',(W/2-26,28,W/2+26,48),relative=0,thickness=0)
  c.showPage()
def start(title,section='The worked example',label=None):
 global P,y
 finish()
 P+=1
 c.bookmarkPage('p'+str(P));c.addOutlineEntry(title,'p'+str(P),level=0)
 txt.append(('\n' if P>1 else '')+'PAGE '+str(P)+'   '+section.upper()+'\n'+title+'\n\n')
 if P>1:
  at(X,36,'THE LANGUAGE TREE','H',8.5,muted,rec=False)
  at(W-X,36,section.upper(),'H',8.5,muted,'r',False)
  ruler(45,blue,.7)
  if label:at(X,71,label.upper(),'H',9.5,red,rec=False)
  at(X,101 if label else 86,title,'R',25.5,ink,rec=False,mw=A)
  y=120 if label else 106
 else:y=25
def center(t,s,f='R',z=14,col=ink):at(W/2,t,s,f,z,col,'c',mw=A)
def block(cx,top,v,b=16):
 x0=cx-b
 for j in range(2):
  for k in range(2):
   bit=(int(v,16)>>(3-j*2-k))&1
   c.setStrokeColor(color(blue));c.setFillColor(color(blue if bit else '#FFFFFF'));c.setLineWidth(.65)
   c.rect(x0+k*b,H-top-(j+1)*b,b,b,fill=1,stroke=1)
   if bit and b>=22:
    at(x0+(k+.5)*b,top+(j+.5)*b+4,'1','M',11,'#FFFFFF','c',False)
   if not bit and b>=22:at(x0+(k+.5)*b,top+(j+.5)*b+4,'0','M',11,blue,'c',False)
def sliceRow(t,word,b=26):
 for i,v in enumerate(word):
  cx=X+(i+.5)*A/4
  at(cx,t,'x = '+str(i),'M',10,muted,'c',False)
  block(cx,t+12,v,b)
  at(cx,t+2*b+30,v,'M',13,blue,'c',False)
 txt.append('Slices from left to right, each read by rows. '+', '.join('x = '+str(i)+', '+v+' = '+format(int(v,16),'04b') for i,v in enumerate(word))+'.\n\n')
start('The Language Tree','English edition')
def panel(x,t,word,q,tone):
 for j,d in enumerate(word):
  for i in range(4):
   filled=int(d,16)&(8>>i)
   c.setStrokeColor(color(tone))
   c.setLineWidth(.72)
   c.setFillColor(color(tone if filled else '#FFFEFB'))
   c.rect(x+(j*2.35+(i%2))*q,H-t-(1+i//2)*q,q,q,fill=1,stroke=1)
def runner(t,v,z=14):
 at(X,t,v,'M',z,blue,mw=A)
def frontmark():
 center(72,'H  R  C  -  Q      ·      M A T H E M A T I C S','H',9.2,red)
 ruler(93,blue,.7)
 center(166,'The Language Tree','R',46,blue)
 center(203,'Recovering Words, Constructions and Routes','I',18.5)
 center(253,'Daniel Bauer','R',16.5)
 # The three rows are the terms and result of the running example.
 for i,(word,tone) in enumerate([('0330',blue),('000F',red),('033F',blue)]):
  t=315+72*i
  panel(147,t,word,20.5,tone)
  at(361,t+24,word,'M',13,tone,rec=False)
 at(117,413,'⊕','U',18,red,rec=False)
 line(111,443,411,col=blue,width=.8)
 txt.append('Cover diagram. Four square slices in each row. Occupied cells in the two top rows combine by exclusive or in the bottom row.\n0330 ⊕ 000F = 033F\n\n')
 center(570,'How much of a construction must we keep','I',14.5,blue)
 center(591,'to read it back in its original order?','I',14.5,blue)
 ruler(646,blue,.7)
 center(675,'English edition     ·     22 December 2026','R',12)
 center(697,'Version 1.0.0-rc.1     /     CC BY-SA 4.0','T',9.1,muted)
frontmark()
start('Contents','Guide')
pr('Begin on page 6 for the calculation. To work backwards, cover the inputs on the title page. Use the three readings on page 12 and the damaged message on page 14.',12.1,16,8)
def toc(p,title):
 global y
 at(X,y+10,title,'R',11.9)
 at(W-X,y+10,str(p),'R',11.9,blue,'r',False)
 txt.append('Page '+str(p)+'\n')
 for j in range(int(X+sw(title,'R',11.9)+11),int(W-X-22),5):
  c.setFillColor(color(faint));c.circle(j,H-y-8,.4,stroke=0,fill=1)
 c.linkRect('', 'p'+str(p),(X,H-y-15,W-X,H-y+2),relative=0,thickness=0)
 gap(17.6)
for hd,items in [
('I     Reading the tree',[(3,'The three questions'),(4,'Symbols, digits and records')]),
('II    A calculation from end to end',[(6,'Combining words and ranking their constructions'),(8,'The open block and its update'),(10,'Two readers and three decisive observations'),(13,'Protection and repair'),(15,'From a sentence to a Lean proof')]),
('III   A change of target',[(18,'Four words with one profile'),(19,'Exercises and worked answers')]),
('IV   What came back?',[(21,'Seven possible outcomes'),(22,'A quartet inside the catalogue'),(23,'Two orders and a missing route'),(25,'Six updates and an unknown starting phase')]),
('V    A fixed rule for every word',[(27,'The cost of losing the origin'),(28,'Six observations in four phases'),(30,'Proof of both lower bounds'),(31,'Changing the selector'),(32,'Exercises and worked answers')]),
('VI   Tables and verification',[(34,'Readers, methods, histories and writing templates'),(38,'The mathematical catalogue and a worked comparison'),(40,'D4 membership, survey and proof register'),(42,'Reproduction, scope and index')])]:
 gap(4);at(X,y+12,hd,'B',13.5,blue,mw=A);gap(20)
 for p,s in items:toc(p,s)

start('Five branches of the language tree','Guide','I    /    Orientation')
pr('Draw a square twice, first from the left and then from the right. The finished drawing hides which edge came first. Before translating, decide what the reader must recover. A set of terms, their order and their grouping carry different information.')
top=y+13
at(X,top+69,'HRC-Q','B',14,blue,rec=False)
line(X+52,top+64,X+69,top+64,blue,.85)
line(X+69,top,X+69,top+128,blue,.85)
for i,(k,name,detail) in enumerate([('S','Readers','24 ways to read a block'),('M','Mathematical methods','48 methods in 25 families'),('D4','History','6 choices of what to retain'),('L','Writing templates','10 controlled notations'),('A','Implementation','3 programs and 1 format')]):
 t=top+i*32
 line(X+69,t,X+89,t,blue,.85)
 at(X+97,t+4,k,'M',11.7,blue,rec=False)
 at(X+125,t+4,name,'B',11.6,ink,rec=False)
 at(X+267,t+4,detail,'R',11.35,muted,rec=False,mw=165)
 txt.append(k+'   '+name+'   '+detail+'\n')
gap(167)
cap('Figure 1. The five branches of the 123-entry inventory. The count includes the root, the five branch headings and the 25 family headings.')
sect('Three questions about the same record')
pr('*Which word was observed?* Choose a reader and a method. In this example S00 forgets some slice details. M09 forgets points hidden below others. Together, at selected phases, they single out one start.')
pr('*How was the word made?* Among shortest D4 constructions, that start admits four ordered pairs. A small number stored alongside it selects the pair. We call this separate field the |side arm|.')
pr('*Which route did it take?* A different reader could have sent the same result. A separate field can name a predecessor. The name still needs evidence.')
proof('The inventory starts on page 34. D4 names the construction catalogue in this book. Its 185 terms generate 2,048 words. The observation model admits all 65,536 words.')
start('Symbols, digits and addresses','Notation','I    /    Symbol register')
pr('Words always have four hexadecimal digits. A rank has two binary digits in this example. Leading zeroes are part of both formats. Thus ~0010~ in a word means sixteen, while ~10~ in a rank means two.')
tab(['Mark','How to read it','See page'],[
('0 … F','One hexadecimal digit represents four bits.','6'),('a, b','Two unknown digits, or two bits in a rank.','12, 13'),('⊕','Exclusive or, applied separately at every bit.','6'),('=','Equality of the two sides.','6'),('0x033F','The word 033F written as a Lean numeral.','17'),('rank','Row number in a fixed list, starting at zero.','7'),('(x,y,z)','Coordinates in the open block.','8'),('i','Site number, from 0 to 15.','8'),('J','Within-slice neighbour parity.','9'),('t','Phase index. Phase 0 is the initial state.','9'),('S00[t]','Slice reading at the indicated phase.','10'),('M09[t]','Mask of maximal occupied sites at that phase.','10'),('M48','One simultaneous neighbour update.','9'),('e, s','Wrong visible bits and known gaps.','13'),('?, ≤, <','Unknown bit, at most, strictly less than.','14, 13')],[80,295,57],['M','R','R'],'llr',11.45,20.2)
sect('Hexadecimal key')
tab(['Digit','Binary','Digit','Binary','Digit','Binary','Digit','Binary'],[[v for j in [i,i+4,i+8,i+12] for v in (format(j,'X'),format(j,'04b'))] for i in range(4)],[47,61]*4,['M']*8,'c'*8,11.3,18.4)
cap('Read a group from left to right with weights 8, 4, 2 and 1. The digit C means 8 + 4 = 12.')
start('How to read a record','Notation','I    /    Symbol register')
pr('A record has a version, a mode, an end word and a side field. The version fixes the catalogue and its ordering rule. Here is the full machine record for the running example.')
code('{"v":"HRCQ-015.1","mode":"order","end":"033F","side":"01"}',10.65)
tab(['Mark or field','Meaning in this edition'],[('v','Version of the record and its decoding rule.'),('mode','Which distinctions must survive translation.'),('end','Four hexadecimal digits, including leading zeroes.'),('side','The rank within the class for that end and mode.'),('{ }   " "   :   ,','Object, quoted strings, key separator, field separator.'),('·','Separator between fields of a controlled sentence.'),('core.en@1','English template, revision 1. German uses core.de@1.'),('=','Binds a field label to its displayed value.'),('( )   [ ]','Grouping or coordinates, and an indexed reading.'),('→','A change of representation or one update.'),('0x   ^^^','Lean hexadecimal prefix and bitwise exclusive or.'),('some   none','A successful return, or absence of a decoded value.'),('∅    –    /','Empty history, zero side bits, name separator.')],[133,299],['M','R'],fs=11.6,rh=20.6)
sect('What actually reaches the decoder?')
pr('For the exercise we withhold this record. The receiver knows the model, the phase labels and the mode. It is given three observation values and a six-place message. It must rebuild both ~end~ and ~side~ before writing the sentence.')
pr('The complete record fixes the word and construction. It contains no reader route. Write S00 + M09 for simultaneous readings and S00 → M09 for a switch of reader.')
proof('An en dash means no side bits. JSON uses an empty string. A slash separates family and term, or register and key. In measurement tables the longer dash marks an omitted slot.')
def step(n,title):
 start(title,'The worked example','II    /    Step '+str(n)+' of 12')
step(1,'Combining two words')
pr('Lay two transparencies on top of each other. Keep a square dark if it is dark on exactly one sheet. Where both sheets are dark, clear the square. This is the bit operation called |exclusive or|, written ⊕.')
tab(['First bit','Second bit','Kept bit','Reading'],[('0','0','0','Both clear'),('0','1','1','Second only'),('1','0','1','First only'),('1','1','0','Both dark, so they cancel')],[65,79,71,217],['M','M','M','R'],'cccl',12,22)
sect('The forward calculation')
pr('Take the two terms in the stated order. Expand each hexadecimal digit with the key on page 4, then work down each column.')
tab(['Role','Word','x = 0','x = 1','x = 2','x = 3'],[('First','0330','0000','0011','0011','0000'),('Second','000F','0000','0000','0000','1111'),('Result','033F','0000','0011','0011','1111')],[83,65,71,71,71,71],['R']+['M']*5,'lccccc',12.15,24)
eq('0330  ⊕  000F  =  033F',15)
pr('Here the occupied squares do not overlap. The result has eight dark squares. Ordinary addition happens to give the same digits on this line.')
sect('Where ordinary addition fails')
pr('Try ~0CC0~ and ~0FFF~. In each middle group, ~1100 ⊕ 1111~ leaves ~0011~. The last group stays ~1111~. The same result, ~033F~, now comes from two different terms.')
proof('Lean reference   ~Trace.example033F~ checks the sample. The general cancellation step in ~Trace.cancel~ works at every bit position.')
step(2,'Finding every shortest sequence')
pr('The D4 catalogue allows 185 distinct nonzero terms. It omits ~033F~. An empty sequence gives zero and a single term gives itself. The pair on page 6 therefore has the shortest possible length.')
sect('A complete search with one free choice')
pr('Choose a first term |a|. To reach ~033F~, the second term must be ~a ⊕ 033F~. Applying the same exclusive or twice restores every bit. This leaves one possible partner per first term. Look it up in the same list of 185 terms.')
eq('0330  ⊕  033F  =  000F',13)
tab(['Row','Rank','First term','Forced partner','Result'],[(str(i),f'{i:02b}',a,b,'033F') for i,(a,b) in enumerate([('000F','0330'),('0330','000F'),('0CC0','0FFF'),('0FFF','0CC0')])],[55,60,99,124,94],['M']*5,'ccccc',12.6,24)
cap('Table 1. The four successful rows, in the order used by version HRCQ-015.1. The second row is numbered 1. Its binary rank is 01.')
sect('Why the rank needs two bits')
pr('All four rows give the same result. A single bit has two possible readings, so at least two rows would have to share one. Two bits give four different readings. The table assigns one to each row.')
pr('Thus two extra bits are necessary and sufficient for a fixed-width field in this example. If the order can be discarded, the first two rows merge, as do the last two. One bit then suffices.')
proof('Lean reference   ~Trace.exhaustive~, ~Trace.exactFour~, ~Trace.shortest~ and ~Trace.minimumBits~. The complete vocabulary is in ~Trace.lean~. Page 40 proves a membership test.')
step(3,'Putting the word in a block')
pr('The result of the construction now becomes the start of an observation. Place its sixteen bits in a block of four slices. Keep the four digits in their written order along the x-axis.')
gap(10)
sliceRow(y,'033F',29)
gap(109)
cap('Figure 2. The word 033F. The upper and lower rows have y = 0 and y = 1. The left and right columns have z = 0 and z = 1. Dark squares carry 1.')
sect('Addresses and weights')
pr('Number the sites in reading order. Moving one slice to the right adds four to the address. Moving down one row adds two. Moving across a column adds one. Address 0 holds the most significant bit.')
eq('i = 4x + 2y + z',13.5)
tab(['Site','Address calculation','Bit position','Hex weight'],[('(0,0,0)','0 + 0 + 0 = 0','15 − 0 = 15','8000'),('(1,1,1)','4 + 2 + 1 = 7','15 − 7 = 8','0100'),('(3,0,1)','12 + 0 + 1 = 13','15 − 13 = 2','0004'),('(3,1,1)','12 + 2 + 1 = 15','15 − 15 = 0','0001')],[81,137,123,91],['M']*4,'lccc',11.9,22.8)
pr('For instance, the last square of the second slice is occupied. Its address is 7, so its contribution is 2 to the power 8, or 256. In four hexadecimal places this is ~0100~.')
proof('The block is open. A neighbour beyond a face contributes zero. The same convention is used by the independent coordinate calculation in ~scan.py~.')
step(4,'Changing all sites together')
pr('At each site, count occupied neighbours one step away along a coordinate axis. Write 1 if that count is odd and 0 if it is even. Read every input from the old block before writing the new block. This is the update M48.')
sect('A shortcut for working on paper')
pr('Within a slice, every square has two neighbours, one across and one vertically. Write ~J~ for their parity pattern. In a slice ~3~ the lower row is dark. Each square has one dark neighbour, so ~J(3) = F~. In a full slice every square has two, giving ~J(F) = 0~. Also ~J(0) = 0~.')
pr('Combine the left slice, the within-slice pattern and the right slice by exclusive or. At an end use zero for the missing slice.')
tab(['x','Old','Left','Within J','Right','New'],[('0','0','0','0','3','3'),('1','3','0','F','3','C'),('2','3','3','F','F','3'),('3','F','3','0','0','3')],[47,73,71,95,78,68],['M']*6,'cccccc',12.4,22.8)
eq('033F  →  3C33  →  3F0C  →  033F',13)
pr('At (1,0,0), only (1,1,0) is occupied among the four neighbours. The new bit is 1, the leading bit of C.')
pr('The third update returns to the start. Six observations, including the initial state, therefore show the same three states twice.')
proof('~Observation.orbit~ checks the six states. The companion scan compares the shift rule with explicit neighbours at all 65,536 starts.')
step(5,'Reading slices and maximal sites')
sect('S00   A symbol for each slice')
pr('Substitute a symbol for each digit. Use the same column in the two rows below and keep the positions of all four slices. For example, C becomes 3. Seeing the symbol 3 leaves four possible original digits.')
tab(['Digit']+list('0123456789ABCDEF'),[['S00']+list('01232367293B3DEF')],[48]+[24]*16,['M']*17,'l'+'c'*16,11.8,22)
eq('3F0C  →  3F03',13)
sect('M09   The maximal occupied sites')
pr('A site lies below another if no coordinate is larger and at least one is smaller. Drop every occupied site below another occupied site. The survivors and all sites below them form the downward closure.')
gap(8);sliceRow(y,'3F0C',22);gap(83)
cap('Figure 3. At phase 2 the last slice occupies only the upper row. It cannot cover the bottom right square of slice 1 in the coordinate order.')
pr('Two maximal sites remain. The full second slice contributes (1,1,1), of weight ~0100~. The last slice contributes (3,0,1), of weight ~0004~. Mark just these two sites in the output mask.')
eq('0100  ⊕  0004  =  0104',13.5)
pr('For ~033F~, the single maximal site (3,1,1) gives ~0001~.')
proof('Lean reference   ~Observation.s00~ and ~Observation.m09~ define the readers. The profile is checked by ~Observation.readings~.')
step(6,'Following two possible starts')
pr('Suppose that only the readings reach us. For each phase, keep every initial word that agrees with all the readings received so far. The pool begins with all 65,536 words, including words outside the D4 catalogue.')
tab(['Phase','State','S00','M09','S00 only','M09 only','Both'],[
(str(i),['033F','3C33','3F0C'][i%3],['033F','3333','3F03'][i%3],['0001','0001','0104'][i%3],'16',['32,768','16,384','512','512','512','64'][i],str([16,8,2,2,2,1][i])) for i in range(6)],[49,62,60,60,69,76,56],['R','M','M','M','R','R','B'],'ccccrrr',12,23)
cap('Table 2. The three right-hand columns count surviving starts after reading through the indicated phase. The State column is shown for checking only.')
sect('Why a repeated reading can matter')
pr('After phase 4 there are two candidates. Follow their actual states for one more step. The S00 readings agree. The two masks at phase 5 share ~0100~. Their other marked sites have weights ~0004~ and ~0002~ respectively.')
tab(['Start','State at 4','State at 5','S00[5]','M09[5]'],[('033F','3C33','3F0C','3F03','0104'),('035F','5C53','3F0A','3F03','0102')],[76,97,97,81,81],['M']*5,'ccccc',12,23)
pr('The observed value is ~0104~. That rules out ~035F~. A repeat in the true sequence can still tell us something new about a rival. The receiver had no right to assume that every candidate would repeat after three steps.')
proof('Lean reference   ~Observation.prefixSizes~ and ~Observation.finalPair~. The independent enumeration in ~Example.py~ also checks the two individual columns.')
step(7,'Why exactly three readings suffice')
pr('We can now shorten the record. A slot identifies a reader and its phase. Select three of the twelve slots and keep their values. Begin with the slice reading at phase 0.')
tab(['Given in order','Remaining possible starts','Count'],[('S00[0] = 033F','0abF with a, b each in {3, 5, A, C}','16'),('M09[2] = 0104','033F   035F   03AF   03CF','4'),('M09[5] = 0104','033F','1')],[123,251,58],['M','M','B'],'llr',11.75,26)
pr('As a check, apply M09[5] immediately after S00[0]. The four survivors are ~033F~, ~053F~, ~0A3F~ and ~0C3F~. Only ~033F~ occurs in both four-word lists.')
sect('Proof that two slots cannot do the job')
pr('Compare the intended start with the following three rivals. Each row gives the entire list of slots at which its values differ from the intended record.')
tab(['Rival','Slots of disagreement','What must be included'],[('0337','S00 at phases 0 to 5','At least one S00 reading'),('053F','M09 at phase 2 alone','M09[2]'),('035F','M09 at phase 5 alone','M09[5]')],[62,171,199],['M','R','R'],'lll',11.9,22.5)
pr('These three lists share no slots. To exclude every rival we must touch all three lists. Hence at least three slots are necessary. The first table shows that three suffice.')
pr('The unit here is a labelled observation. A slot can carry a four-digit mask. This minimum applies to the target ~033F~ among all words with no selector. Page 28 asks for one schedule that works for every target with two selector bits.',11.7)
proof('~Observation.atLeastThree~ and ~Observation.threeSuffice~ prove the minimum. The scan tests all 220 triples. Any S00 slot works with the two required M09 slots.')
step(8,'Protecting the two history bits')
pr('The receiver has recovered ~033F~. There are still four possible sequences on page 7. We need the rank ~01~, and we want to be able to read it even if one bit disappears and another is wrong.')
sect('Writing the six positions')
pr('Call the two rank bits |a| and |b| in that order. Write them in positions 3 and 5. Copy |a| into position 2 and |b| into position 4. In positions 1 and 6 put their exclusive or. Number the positions from 1, left to right.')
tab(['Position','1','2','3','4','5','6'],[('Rule','a ⊕ b','a','a','b','b','a ⊕ b'),('For 01','1','0','0','1','1','1')],[87,76,48,48,48,48,77],['R']+['M']*6,'lcccccc',12,22)
tab(['Rank','Protected word','Positions carrying 1'],[('00','000000','None'),('01','100111','1, 4, 5, 6'),('10','111001','1, 2, 3, 6'),('11','011110','2, 3, 4, 5')],[79,153,200],['M','M','R'],'ccl',12.15,21.5)
sect('Why the damage can be repaired')
pr('Every two distinct rows differ in exactly four places. One known gap can hide at most one difference. Three or more visible differences remain. A received message with one wrong visible bit cannot be within one difference of both rows.')
eq('2e + s = 2 × 1 + 1 = 3 < 4',12.6)
pr('Here |e| counts wrong visible bits and |s| counts known gaps. The two-bit rank determines the history. The four extra positions protect that rank.',11.7)
proof('Lean reference   ~Side.codebook~, ~Side.checkBits~, ~Side.distanceFour~ and ~Side.budget~. This is the two-data-bit instance of the shortened extended Hamming code used in 017.')
step(9,'Repairing a missing bit and a wrong bit')
pr('The sender wrote ~100111~. Erase position 1 without shifting the other positions, then change position 6. The receiver knows where the gap is. It does not know which of the remaining bits is wrong.')
eq('100111  →  ?00111  →  ?00110',14)
pr('Ignore the question mark and compare the five visible bits against each protected word. Keep a row only when it disagrees at most once.')
tab(['Rank','Word','Disagreeing positions','Distance'],[('00','000000','4, 5','2'),('01','100111','6','1'),('10','111001','2, 3, 4, 5, 6','5'),('11','011110','2, 3','2')],[69,103,183,77],['M','M','R','B'],'cclr',12.4,24)
pr('Only the second row qualifies. Restore position 1 to 1 and correct position 6 to 1. Now read positions 3 and 5. They contain ~0~ and ~1~, respectively. The original rank is ~01~.')
sect('Where this promise ends')
pr('Starting with ~000000~, two flips can produce ~100100~. No row lies within one error and the decoder rejects it. A third flip can produce ~100110~, just one position away from ~100111~. The decoder then returns ~01~, although the original rank was ~00~.')
pr('This decoder rejects all messages with two gaps. With no visible errors, two gaps are always repairable. Exercise 4 adds one visible error and shows where recovery fails.')
proof('Lean reference   ~Side.bookDistances~, ~Side.bookReturn~, ~Side.doubleFlip~ and ~Side.tripleFlip~. The exercise lets the reader edit all six positions.')
step(10,'Recovering the English sentence')
pr('Combine the recovered word ~033F~ and rank ~01~ in sequence mode. Read row 1 of Table 1, counting from zero. It gives the terms ~0330~ and ~000F~, in precisely that order. A last exclusive or checks their value.')
eq('(033F, 01)  →  (0330, 000F)',12.8)
pr('The two fields on the left are the word and the rank, in that order.')
sentences=file('Worked.txt').read_text(encoding='utf-8').strip().splitlines()[-3:]
assert sentences[0]==sentences[2] and all(s in file('RoundTrip.lean').read_text() for s in sentences)
for hd,s in zip(('English   ·   recovered record','German   ·   change of template','English   ·   back-translation'),sentences):
 sect(hd)
 a,b=s.split(' · ',3)[:3],s.split(' · ',3)[3]
 code(' · '.join(a)+' ·\n'+b,10.65,15,12)
 txt[-2:]=[s+'\n\n']
cap('Each sentence occupies one line in the file. At the printed line break, use one ordinary space after the middle dot.')
sect('What has been preserved?')
pr('The first and last strings agree character for character. Reading the last line returns the same ordered pair. The labels change with the template. The terms, their order, the result and the two side bits remain fixed.')
pr('Try changing only ~Side bits = 01~ to ~Side bits = 00~. The result is still plausible but the order now contradicts the rank. The English parser rejects the altered sentence.',11.9)
proof('~RoundTrip.printed~, ~backTranslation~ and ~noSilentRelabel~ check these templates. Translation of free prose is outside their scope.')
step(11,'What the return theorem guarantees')
pr('*Return theorem.* Choose any of the four shortest ordered pairs for ~033F~. Supply its three intact, correctly labelled observation values and the protected rank with at most one known gap and one wrong visible bit. The return procedure recovers the original pair. It also recovers the pair after writing an English record, translating it into German and translating it back.')
sect('Proof')
pr('*1. Determine the word.* Each legal pair gives ~033F~. The three readings select precisely this word among all 65,536 possible starts by the argument on page 12.')
pr('*2. Determine the row.* The legal pair occurs in exactly one row of Table 1. Its rank lies between zero and three. By the distance argument on page 13 the damaged side word selects only that rank.')
pr('*3. Recover the ordered pair.* Reading the recovered row returns its first and second terms in order. Interchanging them would select a different row.')
pr('*4. Recover the writing.* For each of the four ranks both template parsers return the rank with which the record was written. Applying the English parser and then writing German, and doing the reverse, therefore preserves the rank. Reading the final English line returns the same pair. This proves the claim.')
sect('What the receiver is allowed to know')
pr('Both ends use the same catalogue, word layout, open boundary, start phase, update rule, code and order convention. The receiver gets no copy of either term. A changed phase label or a damaged observation falls outside this theorem.')
proof('~RoundTrip.complete~ covers every admissible received message for every valid ordered pair in this class. The next page gives the proof for the printed example.')
step(12,'Reading the Lean proof')
pr('The following two extracts are taken directly from ~RoundTrip.lean~. The prefix ~0x~ declares hexadecimal notation. A line ending in ~:= by~ states the claim. The indented lines below it are the proof.')
def excerpt(name):
 s=file('RoundTrip.lean').read_text()
 return s[s.index('theorem '+name+' '):].split('\n\n')[0]
sect('The receiver returns the ordered pair')
code(excerpt('recovered'),8.55,13.2,12)
pr('The proof unfolds the decoder, replaces the damaged word by its proved rank and replaces the three readings by their proved start. The last line checks equality by definition.',11.95)
sect('The final English line also comes back')
code(excerpt('finalLine'),8.28,13.15,11)
pr('The first rewrite uses the ordered pair just obtained. The next line evaluates the writer. The two parts of ~printed~ establish the exact German and English strings. A failed operation would return ~none~ and stop this chain.',11.95)
pr('To locate the general theorem, open ~RoundTrip.lean~ and look for ~theorem complete~. The proof register links each named result to its source.',11.95)
proof('In Lean, ~rw~ rewrites using an equality and ~rfl~ checks equality by reduction. The function ~bind~ passes a successful result to the next operation and propagates a failure unchanged.')
start('A case that stays ambiguous','Practice','III    /    A change of target')
pr('Keep both readers and all six phases. Change the start to ~05A5~. This word is outside D4. It is a legal input in the full observation model.')
tab(['Readers','0','1','2','3','4','5'],[('S00 and M09','32','4','4','4','4','4'),('Both plus S14','4','1','1','1','1','1')],[144,48,48,48,48,48,48],['R']+['R']*6,'lcccccc',12.5,23)
cap('Table 3. Counts of remaining starts after each phase, with the same initial pool of 65,536 words.')
pr('These four starts agree forever under S00 and M09. Every state returns after six updates, as proved on page 25.')
eq('03A3     03C3     05A5     05C5',13.5)
pr('There are two ways forward. An independently supplied two-bit index can identify the third word, ~10~ in increasing order. Alternatively, S14 records multiplicities in a rotated XY view and drops the Z position. With S14 available from the source, only ~05A5~ survives after phase 1.')
sect('Which ambiguity are we resolving?')
pr('The extra index in this example selects a |starting word|. The rank on page 7 selects a |history for a known word|. The two indices can both have width two while answering different questions.')
tab(['Starts per record','Records','Starts accounted for'],[('1','62,224','62,224'),('2','1,584','3,168'),('4','36','144'),('Total','63,844','65,536')],[152,105,175],['R','R','R'],'lrr',11.9,20)
cap('Table 4. All six-phase S00 and M09 records, counted by the number of possible starts. The counts are exhaustive. The upper bound of four also has a general proof for this block.')
start('Exercises','Practice','III    /    Work on paper')
pr('The four questions use the same conventions as the worked example. All the information needed is on pages 4 to 15. Worked answers are on page 20.')
sect('1    Change the order')
pr('Take the sequence ~0FFF ⊕ 0CC0~. Compute the result in binary groups, look up its rank and construct the protected six-position word. Which part of the record changes if the two terms exchange places?')
sect('2    Test the shorter record')
pr('The only readings supplied are ~S00[0] = 033F~ and ~M09[5] = 0104~. List the possible starts. Select one additional slot that resolves the example. Give a rival showing why another S00 reading alone will fail.')
sect('3    Read a damaged message')
pr('The result word is known to be ~033F~. Receive the message below. Write the four visible distances in rank order. Recover the sequence and give the final English side field.')
eq('1?1000',15)
sect('4    Change the rule for missing positions')
pr('A proposed receiver will accept two gaps as well as one visible error. Compare the next message with the protected words for ~00~ and ~01~. Can a deterministic receiver always choose the right rank under that proposal?')
eq('?00?10',15)
proof('The interactive exercise uses the original one-gap rule throughout. For question 4, use the distance table directly. The counterexample asks about a proposed extension.')
start('Worked answers','Practice','III    /    Check the reasoning')
sect('1    Row numbers retain the order')
pr('The middle groups give ~1111 ⊕ 1100 = 0011~. The outside groups give ~0000~ and ~1111~. Thus the result is ~033F~. Row 3 has rank ~11~, and its protected word is ~011110~. Reversal selects row 2, rank ~10~, with protected word ~111001~. The two terms exchange places in the sentence. The result stays fixed.')
sect('2    A missing phase')
pr('The survivors are ~033F~, ~053F~, ~0A3F~ and ~0C3F~. Reading ~M09[2] = 0104~ leaves ~033F~. The rival ~053F~ agrees at every S00 phase. Its only disagreement over the twelve slots is at M09[2], where it gives ~0102~.')
sect('3    Repair and read')
pr('Ignore position 2. Compare positions 1, 3, 4, 5 and 6 in that order.')
tab(['Rank','Protected word','Visible digits','Distance to 11000'],[('00','000000','00000','2'),('01','100111','10111','4'),('10','111001','11001','1'),('11','011110','01110','3')],[65,135,101,131],['M','M','M','R'],'cccr',11.7,20.8)
pr('The third row is the only one within one error. Read ~0CC0 ⊕ 0FFF~ and write ~Side bits = 10~.')
sect('4    Two possible originals')
pr('The visible digits of ~?00?10~ disagree with ~000000~ only at position 5 and with ~100111~ only at position 6. Either starting rank is possible. No decoder using only those digits can guarantee which was sent.')
start('Seven possible outcomes','Joint return','IV    /    Word, construction and route')
pr('Suppose two messengers arrive with the same correctly reconstructed sentence. Can we tell which reader passed it on? The answer depends on what the final record retains about its route.')
sect('One set of candidates')
pr('Write down every permitted triple of word, construction and route. Delete a row if it conflicts with any evidence accepted as binding. Call the remaining set R. Count distinct values in each column of this same set. A count of zero means incompatible, one means unique and two or more mean ambiguous.')
tab(['Word','Construction','Route','Example'],[
('Unique','Unique','Unique','T13'),
('Unique','Unique','Ambiguous','T01'),
('Unique','Ambiguous','Unique','T16'),
('Unique','Ambiguous','Ambiguous','T06'),
('Ambiguous','Ambiguous','Unique','T10'),
('Ambiguous','Ambiguous','Ambiguous','T09'),
('Incompatible','Incompatible','Incompatible','T05')],[105,126,113,88],['R','R','R','M'],'lllc',11.9,21)
cap('The examples are indexed under CASE1. Changing a label’s language leaves the route unchanged.')
sect('Why the list stops here')
pr('If R is empty, every column is empty. Otherwise each column has two possible verdicts. That gives eight combinations. Each construction evaluates to one word, so a unique construction rules out an ambiguous word for either verdict on the route. Six possibilities remain, plus the empty case.')
pr('One value per column gives a single triple. It recovers the actual history if that history was listed and all binding evidence was correct.',11.95)
proof('Lean proves the classification and supplies witnesses in ~JointReturn.exactlySeven~. See also ~JointReturn.uniqueTriple~ and ~JointReturn.reliable~.')
start('A quartet inside the catalogue','Joint return','IV    /    Joint evidence')
pr('Begin with the six aligned pairs of S00 and M09 readings for ~53C5~. Four possible starting words remain. Unlike the example on page 18, all four belong to D4. Each admits twelve shortest ordered constructions.')
eq('33A5      35A3      53C5      55C3',13.1)
sect('One more view')
pr('S14 counts occupied sites along the z direction. Represent each row of two bits by the smallest pair with the same count. Thus ~10~ becomes ~01~ and the other three rows stay as they are.')
tab(['Possible start','33A5','35A3','53C5','55C3'],[('S14 at phase 0','3355','3553','53C5','55C3')],[144,72,72,72,72],['R','M','M','M','M'],'lcccc',12,22)
pr('In this example every construction can come from either S00 or S05 before reaching M09. The extra view, then the rank, then the predecessor remove different uncertainties.')
tab(['Evidence retained','Words','Constructions','Routes','Triples'],[
('Full paired profile','4','48','2','96'),('Add S14[0] = 53C5','1','12','2','24'),('Add local rank 0000','1','1','2','2'),('Confirm S00','1','1','1','1')],[155,58,99,57,63],['R']*5,'lrrrr',11.8,22)
eq('0069  ⊕  53AC  =  53C5',13)
pr('There is a second way to identify this pair. Group the 48 constructions by increasing word. The first two groups occupy ranks 0 through 23. The global rank ~011000~ is 24, the first row for the third word. It supplies both the word and its local rank. Two routes still fit.')
proof('If the catalogue links a rank to a particular route, do the filtering before multiplying counts. Cases T19 and T20 show the effect of this extra restriction.')
start('A rank changes its meaning','Joint return','IV    /    Two orders for 5005')
pr('An editor decides to sort the list of constructions by first term. The row numbers look familiar. The second row still carries the rank ~01~. Read that row in each order.')
tab(['Order','Rank','First','Second','Result'],[
('Grouped by set','01','5555','0550','5005'),
('Lexicographic','01','0AA0','5AA5','5005')],[142,56,75,84,75],['R']+['M']*4,'lcccc',12,24)
sect('Preserving the sequence')
pr('Decode the pair under the old convention. Find that exact ordered pair in the new list and write its new rank. The necessary conversion for ~5005~ is small enough to print in full.')
tab(['Grouped rank','Pair in order','Lexical rank'],[
('00','0550 ⊕ 5555','00'),('01','5555 ⊕ 0550','10'),('10','0AA0 ⊕ 5AA5','01'),('11','5AA5 ⊕ 0AA0','11')],[120,192,120],['M']*3,'ccc',12.15,24)
pr('The first and last ranks stay fixed. The two middle ranks change places. Applying this same conversion twice returns to the original rank. A different word can have an entirely different conversion table.')
sect('How often does this matter?')
pr('Across 356,138 shortest ordered constructions in D4, 5,301 kept their rank under the new ordering. For the other 350,837, copying the number would select the wrong sequence. Converting through the sequence restored every original record.')
proof('The two orderings are compared in ~RankEvidence.lean~. The full count is a separate enumeration in the examples directory.')
start('A route needs its own evidence','Joint return','IV    /    Recovering a predecessor')
pr('For ~033F~ the recovered pair is ~0330 ⊕ 000F~. Now ask which reader preceded M09. Suppose the only choices are S00 and S05, and either may forward exactly the same payload.')
for j,k in enumerate(['S00','S05']):
 t=y+17+47*j
 at(X+24,t+4,k,'M',12.4,blue,rec=False)
 line(X+57,t,X+133,y+40,col=blue,width=.8)
at(X+144,y+44,'M09','M',12.4,red,rec=False)
line(X+177,y+40,X+212,col=blue,width=.8)
at(X+224,y+44,'033F   /   rank 01','M',11.4,blue,rec=False)
txt.append('Either S00 or S05 can send the same record to M09. The record contains 033F and rank 01.\n')
gap(78)
cap('Two predecessors reach the same final reader. Reading the payload again cannot distinguish them.')
tab(['What counts as binding?','Possible predecessors'],[
('Neither claim','S00 or S05'),('Require S05','S05'),('Trust S00, treat S05 as a fallible claim','S00'),('Require both S00 and S05','None')],[286,146],['R','R'],'ll',11.8,23)
sect('A fixed plan')
pr('If every step has an agreed inverse and the route is fixed in advance, follow those inverses in reverse order. No route field is needed to follow that plan. To establish that the sender actually followed it, the receiver needs separate evidence.')
sect('A free choice')
pr('One predecessor chosen freely among 24 needs five bits in a dedicated field of fixed width. Four bits allow only 16 labels. Five allow 32. The extra field identifies the reported predecessor, with the same need for reliable evidence.')
proof('~RouteEvidence.noInverseWithClaim~ gives a failure of recovery from a fallible claim. In this example a contradiction empties the entire joint set, even after a successful word return.')
start('Why six updates close the cycle','Joint return','IV    /    A paper proof')
pr('Write the four digits from left to right as A, B, C and D. The operation J from page 9 replaces each square by the parity of its two neighbours in the same slice. Applying J twice gives zero. There are two ways to return to a square and two to reach its diagonally opposite square.')
sect('Two steps at once')
pr('The first updated slice is ~J(A) ⊕ B~. Its neighbour becomes ~A ⊕ J(B) ⊕ C~. On the second update the two copies of ~J(B)~ cancel. The result is ~A ⊕ C~. At the second slice the two copies of A’s within-slice contribution cancel, as do the two copies of B and the two copies of C’s contribution. Only D remains.')
tab(['Updates','First','Second','Third','Fourth'],[
('0','A','B','C','D'),('2','A ⊕ C','D','A','B ⊕ D'),('4','C','B ⊕ D','A ⊕ C','B'),('6','A','B','C','D')],[80,88,88,88,88],['M']*5,'ccccc',12,25)
cap('Each row follows from the one above by the same two-step rule. This argument uses the open ends and the square cross-section.')
sect('Check it on the example')
eq('033F  →  3F0C  →  3C33  →  033F',13,1,9)
pr('Each arrow on this line covers two updates. The orbit on page 9 takes three single updates to return. Every starting word returns after six updates, although a particular orbit can be shorter.')
pr('This also gives the inverse of one update. Run five more. For two updates, run four more. The latter inverse is the last step of the decoder on page 29.')
proof('~Period.channel~ and ~Period.loop~ prove the identity for every 16-bit word. In the proof, slice 0 is the rightmost digit. It corresponds to the printed x = 3.')
start('Two starts for the same record','Joint return','IV    /    Phase alignment')
pr('Write the two complete rows from page 11 on a strip. Move the first two columns to the far end, keeping the rows together. The strip now starts at the old phase 2.')
tab(['Phase','0','1','2','3','4','5'],[
('S00','033F','3333','3F03','033F','3333','3F03'),('M09','0001','0001','0104','0001','0001','0104'),
('S00 shifted','3F03','033F','3333','3F03','033F','3333'),('M09 shifted','0104','0001','0001','0104','0001','0001')],[93]+[56.5]*6,['R']+['M']*6,'lcccccc',11.9,22)
pr('Now take a receiver that treats the first supplied position as phase 0. Use the complete D4 observation and construction record in order mode. Keep the same joint rank field ~01~ throughout.')
tab(['Left shift','Returned word','Ordered construction'],[
('0 or 3','033F','0330 ⊕ 000F'),('1 or 4','Rejected','3C33 needs five rank bits'),('2 or 5','3F0C','3C3C ⊕ 0330')],[101,124,207],['R','R','M'],'llc',11.9,23)
sect('The missing datum')
pr('At shift 1 the word ~3C33~ has 32 ordered constructions. Rank one needs ~00001~. The supplied ~01~ is too short. At shift 2 a valid rank can still give the wrong origin. If the shift is known, undo it on both full rows. If it is unknown, try every permitted shift and keep every distinct compatible answer.')
pr('These are full paired observations and a joint rank. The three-slot exercise on page 12 assumes the phase labels are already correct. Its guarantee remains conditional on that assumption.')
proof('For an independent check, run the examples from page 42. Page 27 separates the cost of locating a word from the cost of identifying its construction.')
start('The cost of losing the origin','Universal recovery','V    /    Two full rows')
pr('Keep the complete six readings for each reader. Allow all 65,536 starts. The sender knows the original word and the common shift. How many extra bits must a field of fixed width have to identify the original word in the worst case?')
tab(['Shared information','Allowed shifts','Largest group','Bits'],[
('Known phase origin','0','4','2'),('End station only','0, 2, 4','12','4'),('Free entry','0 through 5','24','5')],[158,112,105,57],['R']*4,'llrr',12,22.5)
pr('The middle row assumes a calibrated departure, four stations on a cycle and one phase step per station change. The final station determines shift parity. After removing the known parity, only three even offsets remain.')
sect('The same profile in six positions')
pr('Take the profile of ~03A3~. Each row lists four starts whose profiles become that target under the indicated left shift of both rows.')
tab(['Shift','First','Second','Third','Fourth'],[(str(i),*s.split()) for i,s in enumerate(['03A3 03C3 05A5 05C5','F0A3 F0A5 F0C3 F0C5','A0A3 A0A5 C0C3 C0C5','A350 A550 C330 C530','A300 A500 C300 C500','33F3 35F5 53F3 55F5'])],[72,90,90,90,90],['R']+['M']*4,'ccccc',11.9,19.5)
pr('Each aligned profile permits at most four words by the decoder on the next two pages. Three shifts give at most twelve words. Six give at most twenty-four. The table attains both bounds without a duplicate. Number the candidates from zero. The first powers of two large enough are 4, 16 and 32.')
proof('~Adaptive.exactWidths~ proves the three widths. Each includes the needed alignment information. It pays for word recovery alone. No construction rank is included.')
start('Six observations in four phases','Universal recovery','V    /    The fixed schedule')
pr('The exercise on page 12 singles out one target. We now need one rule that works for every word. Choose the slots before seeing the input. Allow two additional bits from the sender. Assume a known phase origin and intact measurements.')
sect('Read four consecutive phases')
pr('Keep S00 in full at phases 2 and 3. At all four phases keep just the last hexadecimal digit of M09. The dashes mark slots we never need to read.')
tab(['Phase','State for checking','S00','Last digit of M09'],[
('0','033F','—','1'),('1','3C33','—','1'),('2','3F0C','3F03','4'),('3','033F','033F','1')],[63,144,82,143],['R','M','M','M'],'cccc',12.4,23)
sect('The sender chooses two bits')
pr('Use the state after two updates. Number the bits from the right, starting at zero. For each comparison, take the first bit when they differ. If they agree, take the bit eight places farther to the left.')
eq('3F0C  =  0011 1111 0000 1100',13)
tab(['Selector bit','Compare','Decision','Value'],[
('Low','1 and 2','0 differs from 1. Take bit 1.','0'),('High','5 and 6','Both zero. Take bit 13.','1')],[81,83,205,63],['R','R','R','M'],'lllc',11.9,22)
pr('Write the high bit first. The selector is ~10~. The same six readings admit exactly two starts, ~033F~ and ~035F~. Their selectors are ~10~ and ~00~. The extra field chooses ~033F~.')
proof('~Joint.both~ proves the joint minimum of six fixed slots and four phases. The displayed packet uses 2 × 16 + 4 × 4 + 2 = 50 bits. This is a rule for reading measurements. The original word fits in 16 bits.')
start('How the decoder finds the word','Universal recovery','V    /    Sufficiency')
pr('There is a direct way to check a received record. Try every word from ~0000~ to ~FFFF~. Keep the words that match the six values and selector on page 28. Exactly one survives for a valid transmission. Why can two different starts never survive together?')
sect('1    Change the starting point')
pr('Call the phase-2 state U and its successor V. Read the M09 digits in the order 2, 3, 0, 1. By the six-step identity these are phases 0, 1, 4 and 5 relative to U. The two complete S00 readings now describe U and V.',12.1)
sect('2    Recover three quantities in each slice')
pr('For this proof count slices from the right. In a slice keep the two outside bits and the exclusive or of the two middle bits. For slice 0 these quantities follow from the S00 symbol and last M09 digit by a sixteen-row check. Four updates put slice 2 on the right, so the same test works for slice 2 of both U and V.',12.1)
pr('These three quantities respect exclusive or and determine the effect of J. The right edge of V now gives slice 1 of U after cancelling the contribution of J. Slice 2 of V gives slice 3 of U after cancelling J and slice 1. All four triples are known.',12.1)
sect('3    Resolve two pairs of slices')
pr('Pair slice 0 with 2 and slice 1 with 3. Equal middle bits are determined by S00 and the triple. If just one slice has unequal middle bits the selector resolves it. If both do, the selector resolves the first. The intervening slice in V has equal middle bits, so its known update resolves the second.',12.1)
pr('This recovers U. Four further updates recover the original word. For the example the return starts at ~3F0C~ and ends at ~033F~.',12.1)
proof('See ~Low.base~, ~Fourth.transfer~, ~Adaptive.pair~, ~Window.restore~ and ~Joint.roundtrip~. The program in ~lab/Joint.py~ reconstructs the slices directly.')
start('Why fewer readings cannot work','Universal recovery','V    /    Necessity')
pr('Two bits can select at most four alternatives. Even the first three complete pairs of observations agree on all eight words below.')
eq('3003  3005  5003  5005  A003  A005  C003  C005',11.45)
pr('No choice of two bits can repair that ambiguity. A fourth phase is necessary. To count the individual slots, allow a fixed selection anywhere in the six-phase cycle.')
sect('Eight tests for a proposed selection')
pr('In each row, the five distinct words agree at every slot outside the listed set. A working selection must therefore touch at least one slot in each row. This argument allows the receiver to keep the entire value at every selected slot.')
tab(['Reader','Phases','Five witnesses'],[
('S00','0, 2, 4','3767  3B9B  3D9D  5767  5B9B'),('S00','1, 3, 5','0325  0345  0385  0523  0543'),
('M09','0, 2','90A3  90A5  90AA  90AC  90C3'),('M09','0, 4','3393  3595  3A9A  3C9C  5393'),('M09','2, 4','A350  A550  AA50  AC50  C330'),
('M09','1, 3','30A3  30A5  50C3  50C5  A033'),('M09','1, 5','0335  0355  03A5  03C5  0533'),('M09','3, 5','3300  3500  5300  5500  A300')],[68,87,277],['M','R','M'],'lll',12.1,20.5)
pr('S00 needs an even and an odd phase. For M09, any one even phase misses the pair of the other two. Thus at least two even phases are required. The same reasoning applies to the odd phases.')
eq('1 + 1 + 2 + 2 = 6 slots',13,0,9)
pr('Page 28 attains both bounds. Adaptive queries are a separate problem.',11.95)
proof('~Prefix.minimum~ and ~SixMinimum.minimum~ prove necessity. All eight lists of witnesses appear in ~SixMinimum.lean~.')
start('When a changed bit still fits','Universal recovery','V    /    Error detection')
pr('The rank, the selector at the original state and the selector after two updates can all occupy two bits. For the example, each carries a different value. Record the convention before interpreting the bits.')
tab(['Field for 033F','Bits','What the field selects'],[
('Order rank','01','The second pair on page 7'),('Start selector','11','A word given the full rows'),('Phase-2 selector','10','A word given the six slots')],[147,54,231],['R','M','R'],'lcl',12,23)
sect('Try changing the selector')
pr('In the six-slot example change ~10~ to ~00~. The new choice is ~035F~. Its six observations agree with those of ~033F~. Repeating the checks on just these fields accepts the other word. An independent value such as M09 at phase 5 would expose this change.')
sect('A complete substitution test')
pr('For every word replace its correct two-bit selector by each of the other three values. Keep all measurements intact. This makes 65,536 × 3 = 196,608 deliberate substitutions per format.')
tab(['Record and selector','Rejected','Other valid word'],[
('Full rows, start selector','193,008','3,600'),('Six slots, phase-2 selector','181,488','15,120')],[203,94,135],['R']*3,'lrr',11.9,23)
pr('The shorter profile has 51,984 groups of one, 6,384 groups of two and 196 groups of four. Each group of size two admits two directed substitutions. A group of four admits twelve. The count is therefore 6,384 × 2 + 196 × 12 = 15,120.')
pr('This counts possible changes. A real error rate would require a model of which changes occur and how often.',11.85)
proof('The figures come from the exhaustive lab tests. ~Seven.changedTag~ proves a specific failure for the start selector. The protected message on page 13 is a separate field.')
start('Exercises on the inverse problem','Practice','V    /    Work on paper')
sect('5    Reverse two updates')
pr('You receive the intermediate state ~3F0C~ at phase 2. Use the four-update row on page 25 to recover phase 0. Check by applying the two-update row to your result. Count how many distinct states appear over the six phases.')
sect('6    Pay for the right uncertainty')
pr('A calibrated departure and the final station permit the three even offsets. A colleague proposes using three bits because there are only three offsets. Use the profile on page 27 to test the proposal when the receiver must return the original word.')
sect('7    Change the sorting rule')
pr('Read ~5005~ with rank ~01~ in the grouped order. Under the lexical order, which rank must you send to retain the ordered pair? Show a pair that a receiver could return if you copied the old rank without translating it.')
sect('8    Find two different kinds of failure')
pr('Suppose only these two complete rows are admitted to a joint catalogue for the same word.')
tab(['Word','Rank','Route'],[('033F','01','S00 → M09'),('033F','00','S05 → M09')],[118,104,210],['M']*3,'ccc',12,23)
pr('First require rank ~01~ and a predecessor of S05. Then remove the rank requirement while keeping S05. Give the three verdicts in each case. What changes if all four pairs of rank and route are allowed?')
proof('For an interactive version, open cases T19 and T20 in ~lab/returns.html~. The extra restriction is a condition imposed by this catalogue.')
start('Worked answers','Practice','V    /    Check the reasoning')
sect('5    Run the remaining four updates')
pr('Substitute A = 3, B = F, C = 0 and D = C, where the final C is the hexadecimal digit twelve. Reading the four-update row gives the following digits.')
eq('0     F ⊕ C     3 ⊕ 0     F    =    033F',12.4)
pr('Two updates on ~033F~ give ~3F0C~. The three distinct states are ~033F~, ~3C33~ and ~3F0C~. Each occurs twice in the six observations.')
sect('6    Count words, including aligned rivals')
pr('Each offset admits four words in the example, and the twelve words are distinct. Three bits distinguish only eight. Four suffice. A field for the offset alone could use two bits but would leave the word within that offset undetermined.')
sect('7    Translate the rank')
pr('The pair ~5555 ⊕ 0550~ has grouped rank ~01~ and lexical rank ~10~. Keeping ~01~ under the new rule would return ~0AA0 ⊕ 5AA5~. Both pairs evaluate to ~5005~. Checking the result alone cannot detect this change.')
sect('8    Filter the rows together')
pr('With both requirements the catalogue is empty after filtering. All three verdicts are incompatible. With only S05 the second row is the unique triple, so the construction is ~000F ⊕ 0330~.')
pr('If each rank may use either route, both requirements select a unique triple. S05 alone then leaves a unique word, two possible constructions and one route. The set of allowed combinations is part of the mathematical problem.')
proof('The worked answers assume the catalogue and observations stated on the preceding page. If a reader has other independent evidence, apply it as another filter.')

tree={r['ID']:r for r in rows('Sprachbaum')}
six={k:int(r['Klassen']) for r in rows('Gleichheit') for k in r['Kennungen'].split('+')}
def inv(arr,reader=False):
 body=[]
 for r in arr:
  k=r['ID']
  nm=r['Title']
  if k=='M09': nm='Downward closure (maxima)'
  if not reader: fam=tree[tree[k]['Parent']]['Title']
  body.append([k,nm]+([] if reader else [fam])+[format(int(r['Reduziert' if reader else 'Klassen']),','),format(six[k],',')])
 if reader:tab(['ID','Reader','First','Six'],body,[55,219,79,79],['M','R','R','R'],'llrr',11.9,17.35,12)
 else:tab(['ID','Method','Family','First','Six'],body,[42,162,100,64,64],['M','R','R','R','R'],'lllrr',11.35,17.45,12)
start('The 24 readers','Inventory','VI    /    S00–S23')
pr('Each column counts distinct records among 65,536 starts. |First| uses just the initial reading. |Six| uses the ordered readings from phases 0 to 5. A total of 65,536 means every start has a different record.',11.95)
inv(rows('Leser'),True)
cap('For S00, eleven distinct symbols per slice give 11 × 11 × 11 × 11 = 14,641 records at the start. Six phases give 42,112. These are counts across all starts, distinct from the number of candidates for one record on page 11.')
start('Mathematical methods, part one','Inventory','VI    /    M01–M24')
pr('Use the family column to look up related descriptions in the tree. A family groups methods by subject. It does not fix how much information each method preserves.',11.9)
inv(rows('Methoden')[:24])
cap('Compare M03 with M04. M04 omits the highest-degree term of the Boolean normal form. Its first reading has half as many possible records. The last column shows what repeated readings recover.')
start('Mathematical methods, part two','Inventory','VI    /    M25–M48')
pr('M48 computes the next state. For 0001 the output is 0016. Its table identifier is 0001, the unique input producing it. Keep class identifiers distinct from output masks.',11.9)
inv(rows('Methoden')[24:])
cap('There are 24 × 48 = 1,152 reader–method pairs. 436 pairs separate all starts at phase 0, and 735 do so across six phases. Restricting the starts to D4 raises the latter count to 750.')
start('What a history remembers','Inventory','VI    /    Modes and writing templates')
pr('Choose the mode before assigning a rank. The same end word can have different numbers of admissible histories. Each column below counts shortest constructions in the D4 catalogue.')
tab(['Mode','Distinctions kept','033F','6090'],[('set','Unordered terms','2','716'),('order','Terms in order','4','4,296'),('tree','Order and grouping','4','8,592'),('set_id','Terms and names','6','1,730'),('order_id','Order and names','12','10,380'),('tree_id','Order, grouping and names','12','20,760')],[91,202,62,77],['M','R','R','R'],'llrr',11.95,21.5)
pr('For ~033F~, each ordered pair has only one bracketing. The term ~000F~ has four possible names and ~0FFF~ has two. Their partners each have one. This gives six named sets and twelve named orders. In ~6090~ each shortest sequence has three terms, so left and right grouping double the count.')
sect('The ten templates')
pr('The template key has the form ~core.en@1~. Replace ~en~ by one of the following language codes. Revision 1 keeps the underlying record fixed.')
tab(['Code','Language','Code','Language'],[('en','English','zh','Chinese'),('es','Spanish','ja','Japanese'),('fr','French','ar','Arabic'),('pt','Portuguese','hi','Hindi'),('ru','Russian','de','German')],[55,161,55,161],['M','R','M','R'],'llll',11.8,19.5)
pr('The Python and JavaScript examples support all six modes. The C11 example handles ~order~. JSON carries the four fields on page 5. The separate teaching exercise concentrates on the four ordered rows for ~033F~.',11.8)
start('Reading a complete address','Catalogue','VI    /    The mathematical register')
pr('Enter ~M09~ in the offline catalogue. The search returns a method for recovering a downward closure and a calculation with a characteristic polynomial. Both labels are correct. The missing part of the address is the collection name.')
tab(['Address','What the reader will find'],[
('TREE1/M09','Maximal sites representing a downward closure'),
('LK1/M09','Two roots of a characteristic polynomial'),
('CASE1/T01','The book example with two possible routes'),
('LK1/T01','Degrees, radians and phase')],[121,311],['M','R'],'ll',11.9,23)
sect('The four collections')
tab(['Prefix','Records','Contents'],[
('TREE1','123','The tree, including its internal nodes'),
('LK1','200','Worked calculations and finite tests'),
('CASE1','26','Joint return examples'),
('FIELD8','63','Topics with space for further links'),
('Total','412','Distinct complete addresses')],[87,78,267],['M','R','R'],'lrl',11.85,22.5)
pr('Fifty-two short names occur twice. Forty are shared between the tree and the formula collection. Twelve are shared between the formula collection and the cases. A title can also change in translation. Use the complete address when joining two tables.')
sect('The same calculation under four titles')
pr('Each LK1 calculation has an English text and supplied lookup titles in English, German, Russian and Chinese. The example, its address and its formal declarations stay together. The writing templates on page 37 apply to controlled records. They do not translate a chapter of mathematics.')
proof('Find the entire register in ~catalogue/index.html~ or ~catalogue/addresses.csv~. The declaration ~Registry.m09~ illustrates the distinction between the two M09 entries.')
start('From a rectangle to a proof','Catalogue','VI    /    Two checks from the formula table')
pr('Take the rectangle in ~LK1/G01.01~. Its sides are 3/2 and 2. On a grid whose unit is one half, the rectangle is three cells wide and four cells high. What is the correct conversion back to the original units?')
for i in range(3):
 for j in range(4):
  c.setFillColor(color('#F0F5F5' if (i+j)%2==0 else '#FFFFFF'));c.setStrokeColor(color(blue));c.setLineWidth(.6)
  c.rect(X+28+i*24,H-y-8-24*(j+1),24,24,fill=1,stroke=1)
at(X+64,y+120,'3 × 4','M',10.7,blue,'c',False)
at(X+138,y+30,'Area','B',13.5,red,rec=False)
at(X+138,y+52,'12 × (1/2)² = 12/4 = 3','M',12.15,blue,rec=False)
at(X+138,y+81,'Perimeter','B',13.5,red,rec=False)
at(X+138,y+103,'2 × (3 + 4) × 1/2 = 7','M',12.15,blue,rec=False)
txt.append('Three columns and four rows. Area is 12 × (1/2)² = 3. Perimeter is 2 × (3 + 4) × 1/2 = 7.\n')
gap(139)
pr('An area counts squares and a perimeter counts edges. Dividing both totals by two would give the wrong area. The companion square of side 2 has four rows of four cells, so its area is 16/4 = 4.')
tab(['Declaration','Role'],[
('Tafel.G01_01','The earlier numerical check'),
('Replay.G01_01','A second calculation of the same quantities'),
('Statement.G01_01','Equivalence of the two test statements')],[147,285],['M','R'],'ll',11.75,22)
sect('One precaution with subtraction')
pr('For ~LK1/M02~ the determinant is 2 × 4 − 3 × 1 = 5. Switching from integer to natural subtraction is safe because 8 is at least 3. In the reverse order, 3 − 8 gives −5 over the integers and 0 in natural subtraction. Record the inequality before changing types.')
proof('~Bridge.nonnegative~ uses this condition at K03, M02, S09 and R10.01. The 200 equivalences in ~Statements.lean~ compare specific tests, each within its stated domain.')
start('Which starts are admissible?','Verification','VI    /    A membership test for D4')
pr('The D4 terms printed in ~Trace.lean~ generate 2,048 words by exclusive or. Here is a membership test using the site addresses on page 8. Count the occupied sites. Then combine their addresses by exclusive or. Both the count parity and the address result must be zero.')
tab(['Word','Occupied addresses','Count','Address XOR'],[
('033F','6, 7, 10, 11, 12, 13, 14, 15','8','0'),
('05A5','5, 7, 8, 10, 13, 15','6','2'),
('53C5','1, 3, 6, 7, 8, 9, 13, 15','8','0')],[61,218,58,95],['M','R','R','M'],'llrc',11.75,23)
sect('Why this test is sufficient')
pr('All 185 terms pass the two checks by direct inspection of the list. Both checks are linear in the sixteen occupancy bits. Together they give five independent binary constraints. Indeed, the columns for sites 0, 1, 2, 4 and 8 have a leading 1 for count parity followed by the four bits of the address. Adding column 0 to each of the others exhibits four independent address columns.')
pr('Thus at most 2¹¹ = 2,048 words pass. The following eleven legal terms have distinct highest set bits. In any nonempty sum the largest such bit survives, so all 2,048 sums are distinct.')
eq('000F   0033   0055   0096   0330   0550',12,0,6)
eq('0960   1111   2222   4444   8778',12,0,10)
pr('This reaches the upper bound. Membership applies to the starting word. A later state need not belong to D4. For instance, the permitted start ~0033~ moves to ~03CC~ in one update.')
proof('This paper argument is accompanied by an exhaustive independent program in ~book/Membership.py~. It is separate from the numbered Lean declarations.')
start('What the survey counts','Verification','VI    /    Reproducible totals')
pr('For each of 24 readers and 48 methods, ask whether the two records together identify every start in the specified set. A single collision disqualifies that pair. All phases in this table are aligned.')
tab(['Starting set','Phases','Separating pairs','Total'],[
('All 65,536 words','0','436','1,152'),
('All 65,536 words','0 to 5','735','1,152'),
('2,048 D4 words','0 to 5','750','1,152')],[145,80,127,80],['R']*4,'llrr',12,22)
pr('Among D4 words, 1,758 have more than one shortest unordered decomposition. If order matters, the count becomes 1,862. A unique word can therefore leave its construction open.')
sect('The formal register')
tab(['Group of registered declarations','Count'],[
('Prerequisites and registers 015 to 017','268'),('Worked example and additional readings','82'),
('Joint return and phase tests','76'),('Formula replay and other appendix results','272'),
('Bounds and decoders','107'),('Original Werk and Tafel declarations','286'),
('Comparison lemmas and equivalences','209'),('Total distinct names','1,300')],[351,81],['R','R'],'lr',11.8,19.5,10)
pr('Lean reports 632 names without axiom dependencies, 145 with ~propext~ alone, 4 with ~Quot.sound~ alone and 519 with both. None lists ~sorryAx~ or ~Classical.choice~. The register includes earlier results, examples and auxiliary lemmas.',11.95)
proof('The survey uses the stored observation classes. ~survey/check.py~ recomputes the pair counts. ~proofs/Register.csv~ links the selected Lean declarations to their source files and lines.')
start('Repeat the calculations','Verification','VI    /    Companion files')
pr('Extract the companion archive. Open ~index.html~ at its top level or use the paths below directly. The examples, catalogue and exercises run offline once the required programs are installed.')
sect('With a browser')
pr('In ~lab/index.html~ change the order of the two terms. In ~lab/returns.html~ compare T19 and T20. In ~lab/measurements.html~ change the selector for ~033F~ from ~10~ to ~00~. Check which of the three questions each change affects.')
sect('With Python')
pr('From the top directory run the following commands. Python 3.10 or later is sufficient. The second command checks the template round trips. The last two test D4 membership and the pair counts.')
code('python3 -B examples/Example.py\npython3 -B examples/Example.py --check\npython3 -B book/Membership.py\npython3 -B survey/check.py',10.7,15.2,12)
sect('With Lean and Lake')
pr('Use Lean 4.11.0 with its matching Lake. This command builds the proofs in a temporary directory, compares each registered axiom list and checks the 26 joint examples.')
code('python3 -B proofs/check.py',10.7,15.2,12)
pr('For the combined check, including the browser logic and three implementations of ordered histories, install Node.js 18 or later and a C11 compiler as well. The command below uses the top directory as its starting point.')
code('python3 -B verify.py --full',10.7,15.2,8)
proof('The Python and JavaScript tests check program behaviour. The Lean build checks formal statements about the specified models. The two forms of verification have different scopes.')
start('How far the results reach','Reference','VI    /    Scope and provenance')
sect('A precise return question')
pr('Specify the input set, the observations, their order, the admissible errors and the output you want to recover. If you change any of these, test the revised question. The difference between three slots on page 12 and six on page 28 is an example of what can change.')
sect('What remains open')
pr('The minimum on page 30 is for fixed S00 and M09 slots, at most two selector bits and the sixteen-site open block. An adaptive scheme, a different pair of readers, another geometry or a different error budget requires its own argument. The 1,152-pair survey counts distinctions under the stored definitions.')
pr('Of the 63 subject headings, 35 have no assigned calculation or method yet. These headings reserve space for future work. The ten writing templates express structured records. The multilingual titles help locate the same calculation. Neither test establishes equivalence of arbitrary natural-language statements.')
sect('Source line')
pr('Daniel Bauer, |Mathematical Formula Collection|, 12 December 2026. The companion catalogue carries the earlier worked examples, source references and specific comparison notes. Read those notes when converting an expression or comparing a sign convention.')
pr('The construction and observation material follows HRC-Q registers 015 to 017. The worked example, three return levels, phase analysis and selector bounds are collected here with their source files. The model describes a finite mathematical system. Physical interpretations require independent evidence.')
proof('The proof project uses the Lean 4.11.0 standard library. The source register, program tests and accompanying text are supplied together for inspection and reuse.')
start('Index and edition','Reference','VI    /    Finding a result')
tab(['Subject','Pages','Entry point'],[
('Addresses and weights','4, 8, 40','book/Membership.py'),
('Ambiguity','18, 21–22','JointReturn.exactlySeven'),
('Construction rank','7, 23, 37','RankEvidence.lean'),
('Controlled translation','15–17','RoundTrip.complete'),
('Error budget','13–14','Side.distanceFour'),
('Fixed observations','28–30','Joint.both'),
('Full rows and shifts','26–27','Adaptive.exactWidths'),
('Mathematical table','38–39','Statement.G01_01'),
('Reader inventory','34–36','catalogue/addresses.csv'),
('Readers in pairs','36, 41','survey/check.py'),
('Return after six steps','25','Period.loop'),
('Route evidence','21–24','RouteEvidence.lean'),
('Selector changes','31','lab/measurements.html'),
('Symbols and fields','4–5','core.en@1')],[155,76,201],['R','R','M'],'lll',11.55,20.5,15)
sect('Suggested citation')
pr('Bauer, Daniel (2026). |The Language Tree. Recovering Words, Constructions and Routes.| English edition, version 1.0.0-rc.1. HRC-Q.',12.1)
pr('© 2026 Daniel Bauer. Creative Commons Attribution-ShareAlike 4.0 International. The accompanying source includes the licence text. Editorial preparation, programming and checks used AI assistance. Daniel Bauer is the author of the work.',11.65)
proof('English release candidate · 22 December 2026. The text edition follows this pagination. Use a complete register address whenever a short identifier is shared between collections.')
finish()
print('\n',logs)
assert P==44
c.save()
content=''.join(txt).replace('H  R  C  -  Q      ·      M A T H E M A T I C S\nThe Language Tree\n','HRC-Q · Mathematics\n').replace('  |  ','   /   ')
content='Plain-text reading edition. Each page follows the printed book.\nRead the circled plus as exclusive or. In a damaged word a question mark denotes a known gap. Spaced slashes separate table cells.\n\n'+content
(output/'The_Language_Tree.txt').write_text(content,encoding='utf-8')
if logs:raise ValueError('Check the page measurements above')
