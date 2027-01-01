#![allow(dead_code)]
#![forbid(unsafe_code)]
include!("base.rs");
include!("scoredata.rs");
use std::io::Write;
fn main(){
    open();
    let out=std::env::args().nth(1).unwrap();
    let mut admit=std::io::BufWriter::new(std::fs::File::create(format!("{}.admit",out)).unwrap());
    let mut reps=std::io::BufWriter::new(std::fs::File::create(format!("{}.reps",out)).unwrap());
    let mut rays=std::io::BufWriter::new(std::fs::File::create(format!("{}.rays",out)).unwrap());
    for s in &book().sq {
        if admitted(s){writeln!(admit,"{} {:?}",rep(s)[0],rep(s)).unwrap()}
    }
    let x=tables();
    for &i in &x.sel {writeln!(reps,"{} {:?}",rep(&book().sq[i])[0],rep(&book().sq[i])).unwrap()}
    for (id,rs) in x.rays().into_iter().enumerate(){
        for r in rs {writeln!(rays,"{} {} {} {}",id,r.d,r.q[0],r.q[1]).unwrap()}
    }
}
